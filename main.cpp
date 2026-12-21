// =====================================================================
//  AKARI DASH  -  plataformas de precision en C++ puro (Win32 + GDI + waveOut)
//
//  Akari, una chica de coletas rosas, tiene que rescatar a su gato Kuro
//  a traves de 10 niveles largos y dificiles: salto en paredes, sierras
//  fijas, moviles y orbitales, laseres intermitentes, muelles, pinchos y
//  bloques que se desmoronan. Muerte instantanea, reaparicion inmediata.
//
//  Sin librerias externas: ventana, dibujo por pixel, fuente, sonido y
//  musica estan hechos a mano en este archivo.
// =====================================================================
#define WIN32_LEAN_AND_MEAN
#define NOMINMAX
#include <windows.h>
#include <mmsystem.h>
#include <xinput.h>
#include <cmath>
#include <cstdint>
#include <cstdio>
#include <cstring>
#include <cstdlib>
#include <string>
#include <vector>
#include <algorithm>
#include <unordered_set>
#include <queue>

#pragma comment(lib, "user32.lib")
#pragma comment(lib, "gdi32.lib")
#pragma comment(lib, "winmm.lib")

static const int SW = 1280, SH = 720;  // resolucion interna (pantalla)
static const float SC = 2.f;            // pixeles de pantalla por unidad del mundo
static const int OY = 16;               // franja superior del HUD
static const float VW = SW / SC;        // ancho visible del mundo
static const int TS = 16;               // tamano de tile (mundo)
static const int LH = 22;               // alto del nivel en tiles
static const int MAXW = 256;            // ancho maximo de un nivel
static const float PI = 3.14159265f;

// ---------------------------------------------------------------------
//  FISICA (unidades del mundo y segundos)
// ---------------------------------------------------------------------
static const float GRAV      = 1500.f;
static const float JUMP_V    = 430.f;
static const float MAXRUN    = 205.f;
static const float ACC_G     = 2300.f, DEC_G = 2700.f;
static const float ACC_A     = 1600.f, DEC_A = 900.f;
static const float MAXFALL   = 480.f;
static const float WALLSLIDE = 75.f;
static const float WJ_VX     = 230.f, WJ_VY = 400.f, WJ_LOCK = 0.13f;
static const float COYOTE    = 0.08f, JBUF = 0.10f;
static const float SPRING_V  = 820.f;
static const float DASH_V    = 340.f, DASH_T = 0.15f;
static const float SAW_R     = 9.f;    // radio de colision de las sierras
static const float DT        = 1.f / 120.f;
static const float LASER_P = 1.8f, LASER_ON = 0.8f, LASER_WARN = 0.3f;

// =====================================================================
//  FRAMEBUFFER Y DIBUJO VECTORIAL SUAVIZADO (antialiasing por distancia)
// =====================================================================
static uint32_t* FB = nullptr;          // DIB section (tambien sirve para texto GDI)
static HDC memDC = nullptr;
static HBITMAP dibBmp = nullptr;

static inline uint32_t RGB3(int r, int g, int b) { return ((uint32_t)r << 16) | ((uint32_t)g << 8) | (uint32_t)b; }
static inline int CR(uint32_t c) { return (c >> 16) & 255; }
static inline int CG(uint32_t c) { return (c >> 8) & 255; }
static inline int CB(uint32_t c) { return c & 255; }
static inline float clampf(float v, float a, float b) { return v < a ? a : (v > b ? b : v); }
static inline float smooth01(float a, float b, float x) { float t = clampf((x - a) / (b - a), 0, 1); return t * t * (3 - 2 * t); }

static uint32_t lerpc(uint32_t a, uint32_t b, float t) {
    t = clampf(t, 0.f, 1.f);
    return RGB3((int)(CR(a) + (CR(b) - CR(a)) * t), (int)(CG(a) + (CG(b) - CG(a)) * t), (int)(CB(a) + (CB(b) - CB(a)) * t));
}
static inline uint32_t mixc(uint32_t d, uint32_t s, int k) {
    int dr = (d >> 16) & 255, dg = (d >> 8) & 255, db = d & 255;
    int sr = (s >> 16) & 255, sg = (s >> 8) & 255, sb = s & 255;
    return ((uint32_t)(dr + (((sr - dr) * k) >> 8)) << 16) | ((uint32_t)(dg + (((sg - dg) * k) >> 8)) << 8) | (uint32_t)(db + (((sb - db) * k) >> 8));
}

// Destino de dibujo: la pantalla o un lienzo con alfa (para contornos de tinta)
struct Tgt { uint32_t* c; float* a; int w, h, ox, oy; };
static Tgt fbT, cvT;
static Tgt* tg = &fbT;

static inline void BL(int x, int y, uint32_t col, float al) {
    x -= tg->ox; y -= tg->oy;
    if ((unsigned)x >= (unsigned)tg->w || (unsigned)y >= (unsigned)tg->h || al <= 0.004f) return;
    if (al > 1.f) al = 1.f;
    size_t i = (size_t)y * tg->w + x;
    if (tg->a) {
        float A = tg->a[i], na = A + al * (1 - A);
        tg->c[i] = mixc(tg->c[i], col, (int)(al / na * 256.f));
        tg->a[i] = na;
    } else tg->c[i] = mixc(tg->c[i], col, (int)(al * 256.f));
}
static inline void ADD(int x, int y, uint32_t col, float al) {
    if (tg->a) { BL(x, y, col, al * 0.5f); return; }
    if ((unsigned)x >= (unsigned)SW || (unsigned)y >= (unsigned)SH || al <= 0.004f) return;
    uint32_t& d = FB[(size_t)y * SW + x];
    int r = std::min(255, CR(d) + (int)(CR(col) * al));
    int g = std::min(255, CG(d) + (int)(CG(col) * al));
    int b = std::min(255, CB(d) + (int)(CB(col) * al));
    d = RGB3(r, g, b);
}
static inline float cov(float d) { return d <= -0.5f ? 1.f : (d >= 0.5f ? 0.f : 0.5f - d); }
static bool clipBox(int& x0, int& y0, int& x1, int& y1) {
    x0 = std::max(x0, tg->ox); y0 = std::max(y0, tg->oy);
    x1 = std::min(x1, tg->ox + tg->w - 1); y1 = std::min(y1, tg->oy + tg->h - 1);
    return x0 <= x1 && y0 <= y1;
}
static void FR(int x, int y, int w, int h, uint32_t c, float al = 1.f) {
    int x0 = x, y0 = y, x1 = x + w - 1, y1 = y + h - 1;
    if (!clipBox(x0, y0, x1, y1)) return;
    if (al >= 1.f && !tg->a) {
        for (int j = y0; j <= y1; j++) { uint32_t* r = FB + (size_t)j * SW; for (int i = x0; i <= x1; i++) r[i] = c; }
        return;
    }
    for (int j = y0; j <= y1; j++) for (int i = x0; i <= x1; i++) BL(i, j, c, al);
}
// franja horizontal con bordes suavizados
static void hspan(float xa, float xb, int y, uint32_t col, float al) {
    if (xb <= xa) return;
    int a = (int)floorf(xa), b = (int)floorf(xb);
    if (a == b) { BL(a, y, col, al * (xb - xa)); return; }
    BL(a, y, col, al * (a + 1 - xa));
    if (al >= 1.f && !tg->a && (unsigned)y < (unsigned)SH) {
        int i0 = std::max(a + 1, 0), i1 = std::min(b - 1, SW - 1);
        uint32_t* r = FB + (size_t)y * SW;
        for (int i = i0; i <= i1; i++) r[i] = col;
    } else for (int i = a + 1; i < b; i++) BL(i, y, col, al);
    BL(b, y, col, al * (xb - b));
}
static void circ(float cx, float cy, float r, uint32_t col, float al = 1.f) {
    if (r <= 0.05f) return;
    int x0 = (int)floorf(cx - r - 1), x1 = (int)ceilf(cx + r + 1), y0 = (int)floorf(cy - r - 1), y1 = (int)ceilf(cy + r + 1);
    if (!clipBox(x0, y0, x1, y1)) return;
    float rin = std::max(0.f, r - 0.5f), rin2 = rin * rin;
    for (int y = y0; y <= y1; y++) for (int x = x0; x <= x1; x++) {
        float dx = x + 0.5f - cx, dy = y + 0.5f - cy, d2 = dx * dx + dy * dy;
        if (d2 <= rin2) { BL(x, y, col, al); continue; }
        float d = sqrtf(d2) - r;
        if (d < 0.5f) BL(x, y, col, al * cov(d));
    }
}
static void ellip(float cx, float cy, float rx, float ry, float rot, uint32_t col, float al = 1.f) {
    if (rx <= 0.05f || ry <= 0.05f) return;
    float R = std::max(rx, ry) + 1.5f;
    int x0 = (int)floorf(cx - R), x1 = (int)ceilf(cx + R), y0 = (int)floorf(cy - R), y1 = (int)ceilf(cy + R);
    if (!clipBox(x0, y0, x1, y1)) return;
    float cs = cosf(rot), sn = sinf(rot), irx2 = 1.f / (rx * rx), iry2 = 1.f / (ry * ry);
    for (int y = y0; y <= y1; y++) for (int x = x0; x <= x1; x++) {
        float dx = x + 0.5f - cx, dy = y + 0.5f - cy;
        float lx = dx * cs + dy * sn, ly = -dx * sn + dy * cs;
        float f = lx * lx * irx2 + ly * ly * iry2 - 1.f;
        float gx = 2 * lx * irx2, gy = 2 * ly * iry2, g = sqrtf(gx * gx + gy * gy);
        float d = g > 1e-5f ? f / g : -R;
        if (d < 0.5f) BL(x, y, col, al * cov(d));
    }
}
// capsula con radio variable (trazos, mechones, extremidades, hojas de hierba)
static void caps(float ax, float ay, float bx, float by, float ra, float rb, uint32_t col, float al = 1.f) {
    float R = std::max(ra, rb) + 1.f;
    int x0 = (int)floorf(std::min(ax, bx) - R), x1 = (int)ceilf(std::max(ax, bx) + R);
    int y0 = (int)floorf(std::min(ay, by) - R), y1 = (int)ceilf(std::max(ay, by) + R);
    if (!clipBox(x0, y0, x1, y1)) return;
    float vx = bx - ax, vy = by - ay, L2 = vx * vx + vy * vy;
    for (int y = y0; y <= y1; y++) for (int x = x0; x <= x1; x++) {
        float px = x + 0.5f - ax, py = y + 0.5f - ay;
        float t = L2 > 1e-6f ? clampf((px * vx + py * vy) / L2, 0, 1) : 0;
        float qx = px - vx * t, qy = py - vy * t;
        float d = sqrtf(qx * qx + qy * qy) - (ra + (rb - ra) * t);
        if (d < 0.5f) BL(x, y, col, al * cov(d));
    }
}
static void poly(const float* X, const float* Y, int n, uint32_t col, float al = 1.f) {
    float mnx = X[0], mxx = X[0], mny = Y[0], mxy = Y[0];
    for (int i = 1; i < n; i++) { mnx = std::min(mnx, X[i]); mxx = std::max(mxx, X[i]); mny = std::min(mny, Y[i]); mxy = std::max(mxy, Y[i]); }
    int x0 = (int)floorf(mnx - 1), x1 = (int)ceilf(mxx + 1), y0 = (int)floorf(mny - 1), y1 = (int)ceilf(mxy + 1);
    if (!clipBox(x0, y0, x1, y1)) return;
    for (int y = y0; y <= y1; y++) for (int x = x0; x <= x1; x++) {
        float px = x + 0.5f, py = y + 0.5f, md = 1e9f;
        bool in = false;
        for (int i = 0, j = n - 1; i < n; j = i++) {
            if (((Y[i] > py) != (Y[j] > py)) && (px < (X[j] - X[i]) * (py - Y[i]) / (Y[j] - Y[i]) + X[i])) in = !in;
            float ex = X[i] - X[j], ey = Y[i] - Y[j], wx = px - X[j], wy = py - Y[j];
            float L2 = ex * ex + ey * ey, t = L2 > 1e-6f ? clampf((wx * ex + wy * ey) / L2, 0, 1) : 0;
            float qx = wx - ex * t, qy = wy - ey * t;
            md = std::min(md, qx * qx + qy * qy);
        }
        float d = sqrtf(md) * (in ? -1.f : 1.f);
        if (d < 0.5f) BL(x, y, col, al * cov(d));
    }
}
static float rboxD(float px, float py, float cx, float cy, float hx, float hy, float r) {
    float qx = fabsf(px - cx) - hx + r, qy = fabsf(py - cy) - hy + r;
    float ox = std::max(qx, 0.f), oy = std::max(qy, 0.f);
    return sqrtf(ox * ox + oy * oy) + std::min(std::max(qx, qy), 0.f) - r;
}
static void rrect(float x, float y, float w, float h, float r, uint32_t col, float al = 1.f) {
    int x0 = (int)floorf(x - 1), x1 = (int)ceilf(x + w + 1), y0 = (int)floorf(y - 1), y1 = (int)ceilf(y + h + 1);
    if (!clipBox(x0, y0, x1, y1)) return;
    float cx = x + w / 2, cy = y + h / 2;
    r = std::min(r, std::min(w, h) / 2);
    for (int yy = y0; yy <= y1; yy++) for (int xx = x0; xx <= x1; xx++) {
        float d = rboxD(xx + 0.5f, yy + 0.5f, cx, cy, w / 2, h / 2, r);
        if (d < 0.5f) BL(xx, yy, col, al * cov(d));
    }
}
static void rrectStroke(float x, float y, float w, float h, float r, float th, uint32_t col, float al = 1.f) {
    int x0 = (int)floorf(x - th - 1), x1 = (int)ceilf(x + w + th + 1), y0 = (int)floorf(y - th - 1), y1 = (int)ceilf(y + h + th + 1);
    if (!clipBox(x0, y0, x1, y1)) return;
    float cx = x + w / 2, cy = y + h / 2;
    r = std::min(r, std::min(w, h) / 2);
    for (int yy = y0; yy <= y1; yy++) for (int xx = x0; xx <= x1; xx++) {
        float d = fabsf(rboxD(xx + 0.5f, yy + 0.5f, cx, cy, w / 2, h / 2, r)) - th / 2;
        if (d < 0.5f) BL(xx, yy, col, al * cov(d));
    }
}
// banda horizontal con degradado de alfa (niebla, sombras)
static void fogBand(int y0, int y1, uint32_t col, float a0, float a1) {
    for (int y = std::max(0, y0); y <= std::min(SH - 1, y1); y++) {
        float a = a0 + (a1 - a0) * (y - y0) / (float)std::max(1, y1 - y0);
        int k = (int)(clampf(a, 0, 1) * 256);
        if (k <= 0) continue;
        uint32_t* r = FB + (size_t)y * SW;
        for (int x = 0; x < SW; x++) r[x] = mixc(r[x], col, k);
    }
}
static void glow(float cx, float cy, float r, uint32_t col, float al) {
    int x0 = (int)floorf(cx - r), x1 = (int)ceilf(cx + r), y0 = (int)floorf(cy - r), y1 = (int)ceilf(cy + r);
    if (!clipBox(x0, y0, x1, y1)) return;
    float ir = 1.f / r;
    for (int y = y0; y <= y1; y++) for (int x = x0; x <= x1; x++) {
        float dx = x + 0.5f - cx, dy = y + 0.5f - cy, d2 = (dx * dx + dy * dy) * ir * ir;
        if (d2 < 1.f) { float t = 1 - sqrtf(d2); ADD(x, y, col, al * t * t); }
    }
}

// anillo (contorno de circulo)
static void ringS(float cx, float cy, float r, float th, uint32_t col, float al = 1.f) {
    float R = r + th + 1.f;
    int x0 = (int)floorf(cx - R), x1 = (int)ceilf(cx + R), y0 = (int)floorf(cy - R), y1 = (int)ceilf(cy + R);
    if (!clipBox(x0, y0, x1, y1)) return;
    for (int y = y0; y <= y1; y++) for (int x = x0; x <= x1; x++) {
        float dx = x + 0.5f - cx, dy = y + 0.5f - cy;
        float d = fabsf(sqrtf(dx * dx + dy * dy) - r) - th * 0.5f;
        if (d < 0.5f) BL(x, y, col, al * cov(d));
    }
}
// desenfoque de caja sobre toda la pantalla (para la pausa)
static void blurFB(int rad) {
    static std::vector<uint32_t> tmp; tmp.resize((size_t)SW * SH);
    int n = 2 * rad + 1;
    for (int y = 0; y < SH; y++) {
        uint32_t* row = FB + (size_t)y * SW; uint32_t* out = tmp.data() + (size_t)y * SW;
        int r = 0, g = 0, b = 0;
        for (int k = -rad; k <= rad; k++) { uint32_t c = row[std::min(SW - 1, std::max(0, k))]; r += CR(c); g += CG(c); b += CB(c); }
        for (int x = 0; x < SW; x++) {
            out[x] = RGB3(r / n, g / n, b / n);
            uint32_t ca = row[std::min(SW - 1, x + rad + 1)], cb = row[std::max(0, x - rad)];
            r += CR(ca) - CR(cb); g += CG(ca) - CG(cb); b += CB(ca) - CB(cb);
        }
    }
    for (int x = 0; x < SW; x++) {
        int r = 0, g = 0, b = 0;
        for (int k = -rad; k <= rad; k++) { uint32_t c = tmp[(size_t)std::min(SH - 1, std::max(0, k)) * SW + x]; r += CR(c); g += CG(c); b += CB(c); }
        for (int y = 0; y < SH; y++) {
            FB[(size_t)y * SW + x] = RGB3(r / n, g / n, b / n);
            uint32_t ca = tmp[(size_t)std::min(SH - 1, y + rad + 1) * SW + x], cb = tmp[(size_t)std::max(0, y - rad) * SW + x];
            r += CR(ca) - CR(cb); g += CG(ca) - CG(cb); b += CB(ca) - CB(cb);
        }
    }
}

// --- lienzo con alfa: se dibuja el personaje y despues se compone con contorno de tinta ---
static std::vector<uint32_t> cvC;
static std::vector<float> cvA;
static void canvasBegin(int x, int y, int w, int h) {
    cvC.assign((size_t)w * h, 0); cvA.assign((size_t)w * h, 0.f);
    cvT = { cvC.data(), cvA.data(), w, h, x, y };
    tg = &cvT;
}
static void canvasEnd(uint32_t ink, float inkA) {
    tg = &fbT;
    static float W[5][5]; static bool init = false;
    if (!init) { for (int j = 0; j < 5; j++) for (int i = 0; i < 5; i++) W[j][i] = clampf(2.6f - sqrtf((float)((i - 2) * (i - 2) + (j - 2) * (j - 2))), 0, 1); init = true; }
    int w = cvT.w, h = cvT.h;
    for (int y = 0; y < h; y++) for (int x = 0; x < w; x++) {
        float a = cvA[(size_t)y * w + x], m = a;
        if (inkA > 0 && a < 0.999f)
            for (int j = -2; j <= 2; j++) {
                int yy = y + j; if (yy < 0 || yy >= h) continue;
                for (int i = -2; i <= 2; i++) {
                    int xx = x + i; if (xx < 0 || xx >= w) continue;
                    m = std::max(m, cvA[(size_t)yy * w + xx] * W[j + 2][i + 2]);
                }
            }
        if (m <= 0.004f) continue;
        int sx = cvT.ox + x, sy = cvT.oy + y;
        if (inkA > 0) BL(sx, sy, ink, m * inkA);
        if (a > 0.004f) BL(sx, sy, cvC[(size_t)y * w + x], a);
    }
}

// --- textura de ruido suave (roca, niebla) ---
static uint8_t NOISE[256 * 256];
static uint32_t hash32(uint32_t x) { x ^= x >> 16; x *= 0x7feb352dU; x ^= x >> 15; x *= 0x846ca68bU; x ^= x >> 16; return x; }
static float hf(int a, int b) { return (hash32((uint32_t)a * 73856093U ^ (uint32_t)b * 19349663U) & 0xffff) / 65535.f; }
static float frand() { return (rand() & 0x7fff) / 32767.f; }
static float pmod(float a, float m) { float r = fmodf(a, m); return r < 0 ? r + m : r; }
static void genNoiseTex() {
    auto layer = [](int cells, int x, int y, int seed) {
        float fx = x * cells / 256.f, fy = y * cells / 256.f;
        int x0 = (int)fx, y0 = (int)fy; float tx = fx - x0, ty = fy - y0;
        tx = tx * tx * (3 - 2 * tx); ty = ty * ty * (3 - 2 * ty);
        auto v = [&](int i, int j) { return hf((i % cells) + seed * 1000, j % cells); };
        float a = v(x0, y0), b = v(x0 + 1, y0), c = v(x0, y0 + 1), d = v(x0 + 1, y0 + 1);
        return a + (b - a) * tx + (c - a) * ty + (a - b - c + d) * tx * ty;
    };
    for (int y = 0; y < 256; y++) for (int x = 0; x < 256; x++) {
        float n = layer(8, x, y, 1) * 0.5f + layer(16, x, y, 2) * 0.3f + layer(64, x, y, 3) * 0.2f;
        NOISE[y * 256 + x] = (uint8_t)clampf(n * 255.f, 0, 255);
    }
}
static inline int noiseAt(int x, int y) { return NOISE[(y & 255) * 256 + (x & 255)]; }

// --- vineta ---
static uint16_t VIG[SW * SH];
static void genVignette() {
    for (int y = 0; y < SH; y++) for (int x = 0; x < SW; x++) {
        float nx = (x - SW / 2.f) / (SW / 2.f), ny = (y - SH / 2.f) / (SH / 2.f);
        float d = sqrtf(nx * nx * 0.75f + ny * ny);
        VIG[y * SW + x] = (uint16_t)((1.f - 0.55f * smooth01(0.5f, 1.4f, d)) * 256.f);
    }
}
static void applyVignette() {
    for (int i = 0; i < SW * SH; i++) {
        int k = VIG[i]; if (k >= 256) continue;
        uint32_t c = FB[i];
        FB[i] = ((((c >> 16) & 255) * k >> 8) << 16) | ((((c >> 8) & 255) * k >> 8) << 8) | ((c & 255) * k >> 8);
    }
}

// --- texto con fuentes TrueType de Windows (suavizado), escrito sobre el mismo framebuffer ---
struct FontKey { int kind, px; bool it; HFONT f; };
static std::vector<FontKey> fontCache;
static HFONT getFont(int kind, int px, bool it) {
    for (auto& k : fontCache) if (k.kind == kind && k.px == px && k.it == it) return k.f;
    const wchar_t* face = kind == 0 ? L"Segoe UI" : L"Georgia";
    int weight = kind == 0 ? FW_SEMIBOLD : (kind == 1 ? FW_BOLD : FW_NORMAL);
    HFONT f = CreateFontW(-px, 0, 0, 0, weight, it, 0, 0, DEFAULT_CHARSET, OUT_TT_PRECIS, CLIP_DEFAULT_PRECIS,
                          ANTIALIASED_QUALITY, DEFAULT_PITCH, face);
    fontCache.push_back({ kind, px, it, f });
    return f;
}
// kind: 0 interfaz (Segoe UI), 1 titulos (Georgia negrita), 2 Georgia normal.  align: 0 izq, 1 centro, 2 der
static int textW(const char* s, int px, int kind = 0, bool it = false, int spacing = 0) {
    wchar_t w[512]; MultiByteToWideChar(CP_UTF8, 0, s, -1, w, 512);
    SelectObject(memDC, getFont(kind, px, it));
    SetTextCharacterExtra(memDC, spacing);
    SIZE sz; GetTextExtentPoint32W(memDC, w, (int)wcslen(w), &sz);
    return sz.cx;
}
static void text(const char* s, int x, int y, int px, uint32_t col, int align = 0, int kind = 0, bool it = false,
                 uint32_t shadow = 0x05040a, int spacing = 0) {
    wchar_t w[512]; MultiByteToWideChar(CP_UTF8, 0, s, -1, w, 512);
    int n = (int)wcslen(w);
    SelectObject(memDC, getFont(kind, px, it));
    SetBkMode(memDC, TRANSPARENT);
    SetTextCharacterExtra(memDC, spacing);
    SetTextAlign(memDC, (align == 1 ? TA_CENTER : align == 2 ? TA_RIGHT : TA_LEFT) | TA_TOP | TA_NOUPDATECP);
    if (shadow != 0xffffffff) {
        int o = std::max(1, px / 14);
        SetTextColor(memDC, RGB(CR(shadow), CG(shadow), CB(shadow)));
        TextOutW(memDC, x + o, y + o, w, n);
    }
    SetTextColor(memDC, RGB(CR(col), CG(col), CB(col)));
    TextOutW(memDC, x, y, w, n);
    GdiFlush();
}
static void initFramebuffer() {
    BITMAPINFO bi = {};
    bi.bmiHeader.biSize = sizeof(BITMAPINFOHEADER);
    bi.bmiHeader.biWidth = SW; bi.bmiHeader.biHeight = -SH;
    bi.bmiHeader.biPlanes = 1; bi.bmiHeader.biBitCount = 32; bi.bmiHeader.biCompression = BI_RGB;
    memDC = CreateCompatibleDC(nullptr);
    dibBmp = CreateDIBSection(memDC, &bi, DIB_RGB_COLORS, (void**)&FB, nullptr, 0);
    SelectObject(memDC, dibBmp);
    fbT = { FB, nullptr, SW, SH, 0, 0 };
    tg = &fbT;
    genNoiseTex();
    genVignette();
}

// =====================================================================
//  AUDIO: mezclador propio sobre waveOut (musica chiptune + efectos)
// =====================================================================
static const int SR = 22050;
enum { S_JUMP, S_WALL, S_DIE, S_WIN, S_CRUMBLE, S_SELECT, S_LAND, S_SPRING, S_DASH, S_FRAG, S_MEDAL, S_CRYSTAL, S_COUNT };
static std::vector<float> sfxData[S_COUNT];
struct Voice { int id; size_t pos; bool on; };
static Voice voices[8];
static CRITICAL_SECTION audioCS;
static HWAVEOUT hwo = nullptr;
static const int NBUF = 4, BUFLEN = 1024;
static WAVEHDR whdr[NBUF];
static int16_t abuf[NBUF][BUFLEN];
static volatile bool audioRun = true;
static volatile bool musicOn = true;
static volatile int musicTheme = 0;
static HANDLE audioThreadH = nullptr;

static void playSfx(int id) {
    if (!hwo) return;
    EnterCriticalSection(&audioCS);
    int slot = 0;
    for (int i = 0; i < 8; i++) if (!voices[i].on) { slot = i; break; }
    voices[slot] = { id, 0, true };
    LeaveCriticalSection(&audioCS);
}

static uint32_t nrng = 12345;
static float noise() { nrng ^= nrng << 13; nrng ^= nrng >> 17; nrng ^= nrng << 5; return (nrng & 0xffff) / 32768.f - 1.f; }
static float mtof(int n) { return 440.f * powf(2.f, (n - 69) / 12.f); }

static void genSfx() {
    auto sq = [](float ph, float duty) { return fmodf(ph, 1.f) < duty ? 1.f : -1.f; };
    { auto& d = sfxData[S_JUMP]; int n = (int)(SR * 0.09f); float ph = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; ph += (300 + 520 * t) / SR; d.push_back(sq(ph, 0.5f) * 0.16f * (1 - t)); } }
    { auto& d = sfxData[S_WALL]; int n = (int)(SR * 0.08f); float ph = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; ph += (520 + 600 * t) / SR; d.push_back(sq(ph, 0.25f) * 0.15f * (1 - t)); } }
    { auto& d = sfxData[S_DIE]; int n = (int)(SR * 0.4f); float ph = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; ph += (240 - 190 * t) / SR; float e = (1 - t) * (1 - t);
        d.push_back((noise() * 0.30f + sq(ph, 0.5f) * 0.18f) * e); } }
    { auto& d = sfxData[S_WIN]; int notes[] = { 72, 76, 79, 84, 88 }; float ph = 0;
      for (int k = 0; k < 5; k++) { int n = (int)(SR * (k == 4 ? 0.3f : 0.08f)); float f = mtof(notes[k]);
        for (int i = 0; i < n; i++) { float t = i / (float)n; ph += f / SR; d.push_back(sq(ph, 0.25f) * 0.14f * (k == 4 ? 1 - t : 1.f)); } } }
    { auto& d = sfxData[S_CRUMBLE]; int n = (int)(SR * 0.14f); float lp = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; lp += (noise() - lp) * 0.25f; d.push_back(lp * 0.5f * (1 - t)); } }
    { auto& d = sfxData[S_SELECT]; int n = (int)(SR * 0.05f); float ph = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; ph += 880.f / SR; d.push_back(sq(ph, 0.5f) * 0.12f * (1 - t)); } }
    { auto& d = sfxData[S_LAND]; int n = (int)(SR * 0.05f); float lp = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; lp += (noise() - lp) * 0.15f; d.push_back(lp * 0.25f * (1 - t)); } }
    { auto& d = sfxData[S_SPRING]; int n = (int)(SR * 0.22f); float ph = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; ph += (180 + 900 * t * t) / SR; d.push_back(sinf(ph * 2 * PI) * 0.25f * (1 - t)); } }
    { auto& d = sfxData[S_DASH]; int n = (int)(SR * 0.16f); float lp = 0, ph = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; lp += (noise() - lp) * (0.5f - 0.4f * t); ph += (900 - 600 * t) / SR;
        d.push_back((lp * 0.35f + sinf(ph * 2 * PI) * 0.08f) * (1 - t)); } }
    { auto& d = sfxData[S_FRAG]; int notes[] = { 88, 91, 96 }; float ph = 0;
      for (int k = 0; k < 3; k++) { int n = (int)(SR * (k == 2 ? 0.22f : 0.06f)); float f = mtof(notes[k]);
        for (int i = 0; i < n; i++) { float t = i / (float)n; ph += f / SR; d.push_back(sinf(ph * 2 * PI) * 0.16f * (k == 2 ? 1 - t : 1.f)); } } }
    { auto& d = sfxData[S_MEDAL]; int n = (int)(SR * 0.35f); float p1 = 0, p2 = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; p1 += mtof(84) / SR; p2 += mtof(91) / SR;
        d.push_back((sinf(p1 * 2 * PI) + sinf(p2 * 2 * PI) * 0.6f) * 0.12f * expf(-t * 4)); } }
    { auto& d = sfxData[S_CRYSTAL]; int n = (int)(SR * 0.18f); float ph = 0;
      for (int i = 0; i < n; i++) { float t = i / (float)n; ph += (1400 + 900 * t) / SR; d.push_back(sinf(ph * 2 * PI) * 0.14f * (1 - t)); } }
}

// Musica original: 8 compases por tema, en corcheas (64 pasos). 0 = silencio.
static const int LEAD[2][64] = {
    { 69,0,72,0,76,0,74,72,  0,69,0,67,69,0,0,0,  65,0,69,0,72,0,71,69,  0,67,0,64,67,0,0,0,
      72,0,76,0,79,0,77,76,  0,74,0,72,74,0,76,0,  71,0,74,0,79,0,77,74,  76,0,0,0,0,0,0,0 },
    { 74,0,77,0,81,0,79,77,  76,0,74,0,0,0,69,0,  74,0,77,0,79,0,81,0,  79,0,76,0,72,0,0,0,
      77,0,81,0,86,0,84,81,  79,0,77,0,76,0,77,0,  76,0,72,0,79,0,76,0,  74,0,0,0,0,0,0,0 } };
static const int BASS[2][8] = { { 45,45,41,43,48,43,40,40 }, { 38,38,34,36,38,41,36,33 } };
static const int BASSPAT[8] = { 0,0,12,0,0,0,12,7 };
static const float BPM[2] = { 150.f, 164.f };

static void synth(float* out, int n) {
    static int curTheme = -1, step = -1;
    static double tAcc = 0;
    static float phL = 0, phB = 0, phK = 0, fL = 0, fB = 0, eL = 0, eB = 0, eK = 0, eS = 0, eH = 0, lastN = 0;
    static std::vector<float> delay(SR / 4, 0.f);
    static size_t dpos = 0;
    const float dL = expf(-1.f / (0.20f * SR)), dB = expf(-1.f / (0.16f * SR)), dK = expf(-1.f / (0.10f * SR)),
                dS = expf(-1.f / (0.07f * SR)), dH = expf(-1.f / (0.025f * SR));
    int th = musicTheme;
    if (th != curTheme) { curTheme = th; step = -1; tAcc = 1e9; }
    double stepLen = 60.0 / BPM[th] / 2.0;
    for (int i = 0; i < n; i++) {
        tAcc += 1.0 / SR;
        if (tAcc >= stepLen) {
            tAcc = (tAcc > 1e8) ? 0 : tAcc - stepLen;
            step = (step + 1) % 64;
            int e = step % 8;
            int ln = LEAD[th][step];
            if (ln) { fL = mtof(ln); eL = 1.f; }
            fB = mtof(BASS[th][step / 8] + BASSPAT[e]); eB = 1.f;
            if (e == 0 || e == 4) { eK = 1.f; phK = 0; }
            if (e == 2 || e == 6) eS = 1.f;
            if (e & 1) eH = 1.f;
        }
        float s = 0;
        phL += fL / SR; if (phL >= 1) phL -= 1;
        s += (phL < 0.25f ? 1.f : -1.f) * eL * 0.075f;
        phB += fB / SR; if (phB >= 1) phB -= 1;
        s += (4.f * fabsf(phB - 0.5f) - 1.f) * eB * 0.20f;
        phK += (40.f + 90.f * eK) / SR;
        s += sinf(phK * 2 * PI) * eK * 0.30f;
        float nz = noise();
        s += nz * eS * 0.09f;
        s += (nz - lastN) * eH * 0.035f; lastN = nz;
        eL *= dL; eB *= dB; eK *= dK; eS *= dS; eH *= dH;
        float d = delay[dpos];
        delay[dpos] = s * 0.5f + d * 0.35f;
        dpos = (dpos + 1) % delay.size();
        out[i] = s + d * 0.35f;
    }
}

static void fillAudio(int16_t* buf) {
    static float mix[BUFLEN];
    if (musicOn) synth(mix, BUFLEN); else memset(mix, 0, sizeof(mix));
    for (int i = 0; i < BUFLEN; i++) mix[i] *= 0.55f;
    EnterCriticalSection(&audioCS);
    for (Voice& v : voices) {
        if (!v.on) continue;
        const std::vector<float>& d = sfxData[v.id];
        for (int i = 0; i < BUFLEN && v.pos < d.size(); i++) mix[i] += d[v.pos++];
        if (v.pos >= d.size()) v.on = false;
    }
    LeaveCriticalSection(&audioCS);
    for (int i = 0; i < BUFLEN; i++) buf[i] = (int16_t)(clampf(mix[i], -1.f, 1.f) * 30000.f);
}

static DWORD WINAPI audioThread(LPVOID) {
    while (audioRun) {
        for (int i = 0; i < NBUF; i++) {
            if (whdr[i].dwFlags & WHDR_DONE) {
                fillAudio(abuf[i]);
                waveOutWrite(hwo, &whdr[i], sizeof(WAVEHDR));
            }
        }
        Sleep(3);
    }
    return 0;
}

static void audioInit() {
    InitializeCriticalSection(&audioCS);
    genSfx();
    WAVEFORMATEX wf = {};
    wf.wFormatTag = WAVE_FORMAT_PCM; wf.nChannels = 1; wf.nSamplesPerSec = SR; wf.wBitsPerSample = 16;
    wf.nBlockAlign = 2; wf.nAvgBytesPerSec = SR * 2;
    if (waveOutOpen(&hwo, WAVE_MAPPER, &wf, 0, 0, CALLBACK_NULL) != MMSYSERR_NOERROR) { hwo = nullptr; return; }
    for (int i = 0; i < NBUF; i++) {
        whdr[i] = {};
        whdr[i].lpData = (LPSTR)abuf[i];
        whdr[i].dwBufferLength = BUFLEN * 2;
        waveOutPrepareHeader(hwo, &whdr[i], sizeof(WAVEHDR));
        fillAudio(abuf[i]);
        waveOutWrite(hwo, &whdr[i], sizeof(WAVEHDR));
    }
    audioThreadH = CreateThread(nullptr, 0, audioThread, nullptr, 0, nullptr);
}
static void audioShutdown() {
    if (!hwo) return;
    audioRun = false;
    WaitForSingleObject(audioThreadH, 500);
    waveOutReset(hwo);
    for (int i = 0; i < NBUF; i++) waveOutUnprepareHeader(hwo, &whdr[i], sizeof(WAVEHDR));
    waveOutClose(hwo);
}

// =====================================================================
//  MUNDO
//  Caracteres del mapa:
//    #  bloque solido          .  vacio
//    ^ v > <  pinchos (apuntando arriba / abajo / derecha / izquierda)
//    C  bloque que se desmorona    B  muelle      L  emisor de laser
//    P  salida de Akari            G  Kuro (meta)
//  Las sierras y los laseres se crean con funciones (ver LB).
// =====================================================================
static int LWc = 40;                       // ancho del nivel actual (tiles)
static char grid[LH][MAXW];
static int crumbleS[LH][MAXW];
static float crumbleT[LH][MAXW];
static float springT[LH][MAXW];

enum { SAW_FIXED, SAW_H, SAW_V, SAW_ORBIT };
struct Saw { int type; float x, y, x0, y0, a, b, v, R, w, ph; };
struct Laser { int c, r; float ph; };
static std::vector<Saw> saws;
static std::vector<Laser> lasers;
// torretas (disparan proyectiles lentos), estalactitas (caen de forma ciclica), fragmentos de luz
struct Turret { int c, r, dx, dy; float ph, P, range; };
struct Drip { int c, r; float ph, P, fall; };
struct Frag { float x, y; bool got; };
static std::vector<Turret> turrets;
static std::vector<Drip> drips;
static std::vector<Frag> frags;
static const float SHOT_V = 150.f, SHOT_R = 4.f, DRIP_G = 1400.f;

//    T  torreta   D  cristal de dash (las torretas, estalactitas y fragmentos se crean con funciones)
// Constructor de niveles: coordenadas en tiles (columna, fila). Fila 0 = techo,
// el suelo normal ocupa las filas 19-21, asi que Akari pisa la fila 18.
struct LB {
    void box(int x, int y, int w, int h, char ch = '#') {
        for (int j = y; j < y + h; j++) for (int i = x; i < x + w; i++)
            if (j >= 0 && j < LH && i >= 0 && i < LWc) grid[j][i] = ch;
    }
    void ground(int a, int b) { box(a, 19, b - a + 1, 3); }
    void pit(int a, int b) { box(a, 19, b - a + 1, 3, '.'); }
    void row(int x, int y, int n, char ch) { box(x, y, n, 1, ch); }
    void col(int x, int y, int n, char ch) { box(x, y, 1, n, ch); }
    void c(int x, int y) { box(x, y, 1, 1, 'C'); }
    void start(int x, int y) { box(x, y, 1, 1, 'P'); }
    void goal(int x, int y) { box(x, y, 1, 1, 'G'); }
    void spring(int x, int y) { box(x, y, 1, 1, 'B'); }
    void saw(int x, int y) { float cx = x * 16 + 8.f, cy = y * 16 + 8.f; saws.push_back({ SAW_FIXED, cx, cy, cx, cy, 0, 0, 0, 0, 0, 0 }); }
    void sawH(int x, int y, int c0, int c1, float v) {
        float cx = x * 16 + 8.f, cy = y * 16 + 8.f;
        saws.push_back({ SAW_H, cx, cy, cx, cy, c0 * 16 + 8.f, c1 * 16 + 8.f, v, 0, 0, 0 });
    }
    void sawV(int x, int y, int r0, int r1, float v) {
        float cx = x * 16 + 8.f, cy = y * 16 + 8.f;
        saws.push_back({ SAW_V, cx, cy, cx, cy, r0 * 16 + 8.f, r1 * 16 + 8.f, v, 0, 0, 0 });
    }
    // centro en unidades de tile (puede ser fraccionario), radio en pixeles, w en rad/s
    void orbit(float cx, float cy, float R, float w, float ph) {
        float px = cx * 16, py = cy * 16;
        saws.push_back({ SAW_ORBIT, px, py, px, py, 0, 0, 0, R, w, ph });
    }
    void laser(int x, int y, float ph) { box(x, y, 1, 1, 'L'); lasers.push_back({ x, y, ph }); }
    void turret(int x, int y, int dx, int dy, float ph, float P = 1.8f) { box(x, y, 1, 1, 'T'); turrets.push_back({ x, y, dx, dy, ph, P, 0 }); }
    void drip(int x, int y, float ph, float P = 2.4f) { drips.push_back({ x, y, ph, P, 0 }); }
    void frag(int x, int y) { frags.push_back({ x * 16 + 8.f, y * 16 + 8.f, false }); }
    void crystal(int x, int y) { box(x, y, 1, 1, 'D'); }
};

// ---------------------------------------------------------------------
//  NIVELES
// ---------------------------------------------------------------------
static void L1(LB& b) {   // PRIMER PASO
    b.ground(0, 14); b.start(2, 18);
    b.ground(20, 27); b.saw(24, 18);
    b.box(27, 1, 6, 13); b.row(27, 14, 6, 'v');              // techo bajo: salto corto
    b.ground(32, 72);
    b.box(41, 16, 7, 3);                                       // escalon
    b.box(48, 2, 2, 12); b.box(52, 4, 2, 15);                  // chimenea
    b.col(50, 8, 2, '>');
    b.sawH(60, 18, 55, 70, 120);
    b.c(75, 17); b.c(78, 17);                                  // puente que se rompe
    b.ground(81, 103);
    b.row(85, 18, 2, '^'); b.row(90, 18, 3, '^');
    b.box(89, 1, 5, 13); b.row(89, 14, 5, 'v');
    b.orbit(97.5f, 16.5f, 32, 2.4f, 0);
    b.goal(100, 18);
    b.frag(30, 16); b.frag(51, 2); b.frag(97, 16);
    b.drip(36, 1, 0.f); b.drip(64, 1, 0.5f);
}
static void L2(LB& b) {   // PAREDES
    b.ground(0, 13); b.start(2, 18);
    b.box(8, 1, 2, 14); b.box(12, 4, 2, 15);
    b.col(10, 11, 2, '>'); b.col(11, 7, 2, '<');
    b.box(18, 6, 2, 9); b.box(24, 3, 2, 9); b.box(30, 7, 2, 9);   // pilares sobre el vacio
    b.row(31, 6, 1, '^');
    b.ground(36, 95);
    b.box(40, 1, 2, 13); b.box(45, 5, 2, 14);
    b.col(44, 9, 2, '<'); b.col(42, 6, 2, '>');
    b.pit(47, 55);
    b.c(49, 10); b.c(53, 13);
    b.row(62, 18, 5, '^'); b.box(61, 1, 7, 13); b.row(61, 14, 7, 'v');
    b.box(74, 3, 2, 16);                                       // pared solitaria
    b.saw(70, 10);
    b.sawH(84, 18, 78, 92, 140);
    b.goal(92, 18);
    b.frag(25, 2); b.frag(51, 8); b.frag(70, 15); b.crystal(49, 7);
}
static void L3(LB& b) {   // SIERRAS
    b.ground(0, 111); b.start(2, 18);
    b.saw(8, 18); b.saw(13, 18);
    b.box(20, 14, 5, 1); b.orbit(22.5f, 14.5f, 48, 2.0f, 0);
    b.pit(30, 34); b.sawV(32, 12, 6, 17, 130);
    b.sawH(42, 18, 37, 58, 120); b.sawH(52, 18, 37, 58, -150);
    b.pit(61, 86);
    b.box(62, 16, 3, 1); b.box(67, 13, 3, 1); b.box(72, 10, 3, 1); b.box(77, 13, 3, 1); b.box(82, 16, 3, 1);
    b.sawV(66, 4, 2, 18, 120); b.sawV(71, 14, 2, 18, 130); b.sawV(76, 4, 2, 18, 140); b.sawV(81, 14, 2, 18, 150);
    b.box(90, 1, 15, 14);                                      // tunel de sierras
    b.saw(93, 18); b.saw(99, 18); b.saw(96, 15); b.saw(102, 15);
    b.goal(108, 18);
    b.frag(22, 12); b.frag(74, 7); b.frag(96, 17);
}
static void L4(LB& b) {   // DESMORONA
    b.ground(0, 6); b.start(2, 18);
    b.c(9, 17); b.c(12, 17); b.c(15, 17); b.c(18, 14); b.c(21, 11); b.c(22, 11);
    b.box(25, 11, 3, 1);
    b.c(31, 13); b.c(34, 15); b.c(37, 17); b.c(40, 17); b.c(43, 17);
    b.box(36, 1, 11, 12); b.row(36, 13, 11, 'v');
    b.box(46, 17, 3, 1);
    b.col(52, 8, 9, 'C');                                      // pared que se rompe
    b.box(56, 4, 2, 15);
    b.c(61, 10); b.c(64, 10); b.c(67, 10); b.c(70, 10);
    b.sawH(65, 8, 59, 73, 100);
    b.box(73, 10, 3, 1);
    b.row(79, 15, 17, 'C');
    b.saw(84, 14); b.saw(90, 14);
    b.ground(97, 111); b.goal(107, 18);
    b.frag(26, 8); b.frag(65, 8); b.frag(87, 12);
    b.drip(82, 1, 0.f); b.drip(93, 1, 0.5f);
}
static void L5(LB& b) {   // LA TORRE
    b.ground(0, 67); b.start(2, 18);
    b.box(4, 1, 2, 12); b.box(9, 6, 5, 13);
    b.col(6, 9, 2, '>'); b.col(8, 13, 2, '<');
    b.row(11, 5, 2, '^');
    b.pit(14, 19); b.sawV(17, 3, 1, 18, 150);
    b.box(20, 9, 5, 10);
    b.box(26, 1, 2, 14); b.box(31, 3, 3, 16);
    b.col(30, 6, 2, '<'); b.col(28, 9, 2, '>'); b.saw(29, 18);
    b.box(38, 1, 2, 15);
    b.saw(35, 9); b.saw(36, 13); b.row(34, 18, 2, '^');
    b.box(44, 1, 2, 14); b.box(49, 4, 2, 15);
    b.col(48, 5, 2, '<'); b.col(48, 11, 2, '<'); b.col(46, 9, 1, '>');
    b.pit(51, 58);
    b.box(59, 10, 4, 1); b.goal(61, 9);
    b.frag(7, 2); b.frag(22, 6); b.frag(55, 6);
}
static void L6(LB& b) {   // RITMO
    b.ground(0, 121); b.start(2, 18);
    b.laser(10, 1, 0.f); b.laser(14, 1, 0.33f); b.laser(18, 1, 0.66f);
    b.box(24, 1, 30, 13);
    b.sawV(28, 14, 14, 18, 140); b.sawV(33, 18, 14, 18, 140); b.sawV(38, 14, 14, 18, 160);
    b.sawV(43, 18, 14, 18, 160); b.sawV(48, 14, 14, 18, 180);
    b.pit(61, 65); b.pit(73, 77);
    b.laser(63, 1, 0.f); b.laser(75, 1, 0.5f);
    b.sawH(88, 18, 85, 100, 150); b.sawH(97, 18, 85, 100, -150); b.laser(92, 1, 0.25f);
    b.spring(102, 18);
    b.orbit(101.5f, 10.5f, 40, 2.5f, 0);
    b.box(104, 7, 6, 1); b.goal(108, 6);
    b.frag(14, 15); b.frag(63, 15); b.frag(101, 10);
    b.turret(69, 1, 0, 1, 0.f, 1.6f); b.turret(81, 1, 0, 1, 0.5f, 1.6f);
}
static void L7(LB& b) {   // ESCALERA ROTA
    b.ground(0, 6); b.start(2, 18);
    b.c(9, 16); b.c(12, 13); b.c(15, 10); b.c(18, 7);
    b.sawV(13, 1, 1, 18, 150);
    b.box(22, 7, 2, 12);
    b.c(27, 12); b.c(30, 12); b.c(33, 12); b.c(36, 12);
    b.sawH(30, 10, 25, 38, 140); b.laser(31, 1, 0.f);
    b.box(39, 12, 2, 7);
    b.box(43, 1, 2, 9); b.box(47, 5, 2, 14);
    b.col(46, 8, 2, '<'); b.col(45, 5, 2, '>');
    b.c(52, 8); b.c(55, 8); b.sawV(58, 1, 1, 18, 160); b.c(61, 8);
    b.box(64, 8, 3, 11);
    b.ground(67, 121);
    b.sawH(75, 18, 70, 85, 160);
    b.row(90, 18, 4, '^'); b.box(88, 1, 8, 14); b.row(88, 15, 8, 'v');
    b.orbit(113.5f, 15.5f, 40, 3.0f, 0);
    b.goal(116, 18);
    b.frag(15, 7); b.frag(33, 9); b.frag(113, 15);
    b.drip(78, 1, 0.f); b.drip(84, 1, 0.5f);
}
static void L8(LB& b) {   // PINZA
    b.ground(0, 99); b.start(2, 18);
    b.box(5, 1, 2, 14); b.box(10, 4, 2, 15);
    b.col(9, 8, 2, '<'); b.col(7, 12, 2, '>');
    b.col(12, 8, 2, '>'); b.col(12, 14, 2, '>');
    b.box(15, 1, 20, 14);
    b.row(19, 15, 2, 'v'); b.row(27, 15, 2, 'v');
    b.row(19, 18, 2, '^'); b.row(23, 18, 2, '^'); b.row(27, 18, 2, '^'); b.row(31, 18, 2, '^');
    b.box(37, 1, 1, 13); b.box(41, 3, 2, 16);
    b.col(40, 5, 2, '<'); b.col(40, 10, 2, '<'); b.col(38, 7, 2, '>');
    b.pit(43, 55);
    b.saw(45, 8); b.saw(49, 12); b.saw(53, 6); b.c(47, 15); b.c(51, 16);
    b.box(62, 1, 2, 13); b.box(67, 5, 2, 14);
    b.col(66, 7, 2, '<'); b.col(66, 13, 2, '<'); b.col(64, 10, 2, '>');
    b.sawH(75, 18, 69, 92, 160); b.sawH(86, 18, 69, 92, -160);
    b.goal(95, 18);
    b.frag(25, 16); b.frag(49, 9); b.frag(80, 15);
    b.turret(98, 18, -1, 0, 0.f, 2.0f);
}
static void L9(LB& b) {   // CARRUSEL
    b.ground(0, 6); b.start(2, 18);
    b.box(10, 16, 2, 1); b.orbit(11, 16, 36, 2.4f, 0);
    b.box(16, 13, 2, 1); b.orbit(17, 13, 36, -2.4f, 1.f);
    b.box(22, 16, 2, 1); b.sawH(23, 14, 19, 27, 130);
    b.box(28, 13, 2, 1); b.orbit(29, 13, 40, 2.8f, 2.f);
    b.box(34, 10, 2, 1); b.orbit(35, 10, 36, -2.8f, 0.5f);
    b.box(40, 13, 3, 1); b.laser(41, 1, 0.f);
    b.box(47, 13, 2, 1); b.box(53, 10, 2, 1); b.box(59, 13, 2, 1);
    b.sawV(50, 3, 1, 18, 150); b.sawV(56, 15, 1, 18, 150);
    b.box(65, 16, 2, 1); b.orbit(66, 16, 44, 3.0f, 0); b.orbit(66, 16, 44, 3.0f, PI);
    b.box(71, 13, 2, 1); b.box(77, 10, 2, 1); b.box(83, 7, 2, 1);
    b.sawH(72, 11, 69, 87, 160); b.sawH(84, 8, 75, 89, -140);
    b.box(89, 10, 3, 1); b.box(95, 13, 3, 1);
    b.ground(100, 109); b.orbit(104, 18, 32, 2.0f, 0); b.goal(106, 18);
    b.frag(35, 7); b.frag(56, 7); b.frag(84, 4);
}
static void L10(LB& b) {  // CORAZON DE NEON
    b.ground(0, 8); b.start(2, 18);
    b.c(11, 17); b.c(14, 16); b.c(17, 17); b.laser(12, 1, 0.f); b.laser(16, 1, 0.5f);
    b.ground(20, 47);
    b.box(22, 1, 10, 8); b.row(22, 9, 10, 'v');
    b.sawV(24, 10, 10, 18, 170); b.sawV(28, 18, 10, 18, 170);
    b.box(42, 1, 2, 14); b.box(47, 4, 2, 15);
    b.col(46, 6, 2, '<'); b.col(46, 12, 2, '<'); b.col(44, 9, 2, '>');
    b.c(50, 6); b.c(53, 6); b.c(56, 6); b.c(59, 6);
    b.sawH(55, 4, 49, 62, 150); b.row(48, 1, 15, 'v');
    b.ground(66, 95);
    b.spring(70, 18); b.laser(72, 1, 0.3f);
    b.box(74, 6, 4, 1); b.box(78, 7, 2, 12);
    b.sawH(84, 18, 81, 94, 170); b.sawH(90, 18, 81, 94, -170);
    b.box(99, 16, 2, 1); b.orbit(100, 16, 40, 3.0f, 0);
    b.box(105, 13, 2, 1); b.orbit(106, 13, 40, -3.0f, 1.5f);
    b.box(111, 16, 2, 1); b.sawV(108, 1, 1, 18, 170);
    b.box(117, 13, 2, 1); b.orbit(118, 13, 44, 3.2f, 0); b.orbit(118, 13, 44, 3.2f, PI);
    b.box(123, 16, 2, 1); b.laser(124, 1, 0.5f);
    b.ground(129, 139); b.goal(136, 18);
    b.frag(14, 13); b.frag(54, 3); b.frag(114, 11);
    b.drip(37, 1, 0.f, 2.0f);
}

// hint: puntos de paso "col,fila" donde Akari debe estar de pie; solo los usa el bot comprobador.
struct LevelDef { const char* name; int theme; int W; void (*build)(LB&); const char* hint; };
static const LevelDef LEVELS[] = {
    { "Primer paso",     0, 104, L1,  "46,15;53,3;75,16" },
    { "Paredes",         0,  96, L2,  "12,3;30,6;44,12;42,9;44,6;45,4;75,2" },
    { "Sierras",         0, 112, L3,  "36,18;62,15;72,9;82,15" },
    { "Desmorona",       0, 112, L4,  "26,10;47,16;56,3;74,9" },
    { "La torre",        0,  68, L5,  "10,5;22,8;30,13;28,7;32,2;37,18;48,15;46,11;50,3" },
    { "Ritmo",           1, 122, L6,  "56,18;84,18;100,18" },
    { "Escalera rota",   1, 122, L7,  "18,6;39,11;47,4;65,7" },
    { "Pinza",           1, 100, L8,  "9,15;7,10;9,5;11,3;14,18;36,18;41,2;57,18;67,4" },
    { "Carrusel",        1, 110, L9,  "10,15;16,12;22,15;28,12;34,9;41,12;47,12;53,9;59,12;65,15;71,12;77,9;83,6;90,9;96,12" },
    { "Corazón de neón", 1, 140, L10, "14,15;20,18;47,3;59,5;66,18;75,5;99,15;105,12;111,15;117,12;123,15" },
};
static const int NL = (int)(sizeof(LEVELS) / sizeof(LEVELS[0]));
// tiempos objetivo en segundos para las medallas de oro y plata (bronce = terminar el nivel)
static const float GOLD_T[10]   = { 15.f, 19.5f, 15.f, 17.5f, 20.f, 15.f, 19.f, 20.f, 21.f, 23.f };
static const float SILVER_T[10] = { 24.f, 31.f, 23.f, 28.f, 32.f, 24.f, 30.f, 32.f, 33.f, 37.f };
static int medalFor(int lv, int ms) { float t = ms / 1000.f; return t <= GOLD_T[lv] ? 3 : (t <= SILVER_T[lv] ? 2 : 1); }

// =====================================================================
//  ESTADO DEL JUEGO
// =====================================================================
struct Theme {
    uint32_t skyTop, skyMid, skyHor, fog, far_, mid, near_, rockA, rockB, rim, ink, moss, grass,
             spike, spikeSh, saw, sawDark, crumble, accent, glowc;
};
// 0: bosque de bambu entre la niebla   1: ciudad de neon bajo la lluvia
static const Theme TH[2] = {
    { 0x0a1520, 0x21394a, 0x6f9396, 0x86a9a6, 0x47676f, 0x26404d, 0x1b2c37, 0x0b131a, 0x1a2a35, 0xa6d3c7, 0x04070b,
      0x356b5c, 0x79bca2, 0xeee6d6, 0x9a8f80, 0xd9e0e4, 0x5c6b77, 0x6c5a49, 0xffd98a, 0xffe2a6 },
    { 0x050413, 0x18123a, 0x43245f, 0x553a80, 0x2a2456, 0x18153b, 0x1a1736, 0x09081a, 0x17142e, 0x3cf0ff, 0x030208,
      0x24507a, 0x3cf0ff, 0xff5cb8, 0x9e1f68, 0xebe8ff, 0x6656a4, 0x5a408a, 0xff5cb8, 0xff8fd0 },
};
// variantes de final de mundo: el bosque pasa a noche cerrada y la ciudad a tormenta
static const Theme THlate[2] = {
    { 0x04080f, 0x0f1d2b, 0x34505c, 0x4f6c74, 0x2f4a54, 0x1b2f3b, 0x131f28, 0x080d12, 0x141f28, 0x8fc0d8, 0x04070b,
      0x2b5a54, 0x5fa596, 0xe2e6ee, 0x8a90a0, 0xd9e0e4, 0x5c6b77, 0x5c5048, 0xffcf7a, 0xffd9a0 },
    { 0x03030c, 0x0f1230, 0x2a2050, 0x3a3670, 0x221f4a, 0x141436, 0x141230, 0x07071a, 0x12122c, 0x7fb8ff, 0x030208,
      0x24507a, 0x7fb8ff, 0xff4f9a, 0x8e1a58, 0xe0e4ff, 0x5a5aa0, 0x4e3c82, 0xff4f9a, 0xff7fc0 },
};
static Theme THc[2] = { TH[0], TH[1] };
static uint32_t rockPal[2][256];
static void genPalettes() {
    for (int t = 0; t < 2; t++) for (int i = 0; i < 256; i++) rockPal[t][i] = lerpc(TH[t].rockA, TH[t].rockB, i / 255.f);
}
static void setThemeMix(int th, float t) {
    const uint32_t* a = (const uint32_t*)&TH[th]; const uint32_t* b = (const uint32_t*)&THlate[th]; uint32_t* o = (uint32_t*)&THc[th];
    for (size_t i = 0; i < sizeof(Theme) / 4; i++) o[i] = lerpc(a[i], b[i], t);
    for (int i = 0; i < 256; i++) rockPal[th][i] = lerpc(THc[th].rockA, THc[th].rockB, i / 255.f);
}
static void applyLevelTheme(int lv) { setThemeMix(0, 0); setThemeMix(1, 0); setThemeMix(LEVELS[lv].theme, (lv % 5) / 4.f); }

enum { ST_TITLE, ST_PLAY, ST_DEAD, ST_WIN, ST_PAUSE, ST_END };
static int state = ST_TITLE;
static int curLevel = 0, sel = 0;
static float startX, startY, goalX, goalY;

struct Particle { float x, y, vx, vy, life, max, sz, grav; uint32_t c; int kind; };
static std::vector<Particle> parts;

struct Player {
    float x, y, vx, vy; int face; bool ground, jumping, alive;
    float coyote, jbuf, lock, wcoy; int wall, lastWall;
    float anim, sx, sy;
    float dashT, dbuf, trailT; int ddir; bool canDash;
} pl;
static const float PW = 10, PH = 14;

struct Chain { int n; float seg; float x[10], y[10], ox[10], oy[10]; };
static Chain tailA{ 6, 2.6f }, tailB{ 6, 2.6f }, scarf{ 6, 2.4f };

static float gtime = 0, levelTime = 0, deadT = 0, winT = 0, flashT = 0, shakeT = 0, bannerT = 0;
static int deathsLevel = 0, deathsTotal = 0;
static int bestMs[16];
static bool newRecord = false;
static int lastTimeMs = 0;
static int shx = 0, shy = 0;
static float camX = 0;
static bool simMode = false;   // true mientras el bot comprobador resuelve un nivel
static bool xmas = true;       // modo navidad: nieve, gorros, luces y arbol (tecla N)
static bool simTouch = false;  // el bot acepta tocar el objetivo en el aire (fragmentos)
static bool botDash = false;   // el bot puede usar el dash
static float hitstopT = 0, slowT = 0, shakeMag = 0, shakeDur = 0.25f, lightningT = 0;
static int fragsRun = 0;
// puntuacion: combos de estilo en el aire, puntos por nivel y record total en highscore.txt
static int comboN = 0, comboMax = 0, runStyle = 0, lastScore = 0, scoreBest[16], totalBest = 0;
static bool newScoreRec = false, newTotalRec = false, scoreFx = false;
static float comboPulse = 0;
struct Popup { float x, y, life, max; char t[40]; uint32_t c; int px; };
static std::vector<Popup> popups;
static int totalScore() { int t = 0; for (int i = 0; i < 16; i++) t += scoreBest[i]; return t; }
static int medalBest[16], fragBest[16], perfectBest[16];
static int winMedal = 0, winShown = 0; static bool winPerfect = false, newMedal = false;
struct TrailPt { float x, y; int face; float life; };
static std::vector<TrailPt> trail;
static int transPhase = 0, transAct = 0, transArg = 0; static float transT = 0;
static void addShake(float mag, float dur) {
    if (simMode) return;
    if (mag >= shakeMag || shakeT <= 0) { shakeMag = mag; shakeDur = dur; }
    shakeT = std::max(shakeT, dur);
}

struct Amb { float x, y, s, p; };
static Amb amb[90];

// ---------------------------------------------------------------------
//  Guardado de progreso
// ---------------------------------------------------------------------
static std::string savePath() {
    char buf[MAX_PATH]; GetModuleFileNameA(nullptr, buf, MAX_PATH);
    std::string s(buf); size_t p = s.find_last_of("\\/");
    return (p == std::string::npos ? std::string() : s.substr(0, p + 1)) + "akari_progreso_v2.txt";
}
static std::string medalPath() {
    std::string s = savePath();
    return s.substr(0, s.size() - strlen("akari_progreso_v2.txt")) + "akari_medallas.txt";
}
static std::string scorePath() {
    std::string s = savePath();
    return s.substr(0, s.size() - strlen("akari_progreso_v2.txt")) + "highscore.txt";
}
static void loadProgress() {
    memset(bestMs, 0, sizeof(bestMs));
    memset(scoreBest, 0, sizeof(scoreBest));
    if (FILE* h = fopen(scorePath().c_str(), "r")) {
        char line[128];
        while (fgets(line, sizeof(line), h)) {
            int lv, pts;
            if (sscanf(line, "nivel %d %d", &lv, &pts) == 2 && lv >= 1 && lv <= 16) scoreBest[lv - 1] = pts;
        }
        fclose(h);
    }
    totalBest = totalScore();
    memset(medalBest, 0, sizeof(medalBest)); memset(fragBest, 0, sizeof(fragBest)); memset(perfectBest, 0, sizeof(perfectBest));
    if (FILE* g = fopen(medalPath().c_str(), "r")) {
        for (int i = 0; i < NL; i++) if (fscanf(g, "%d %d %d", &medalBest[i], &fragBest[i], &perfectBest[i]) != 3) break;
        fclose(g);
    }
    FILE* f = fopen(savePath().c_str(), "r");
    if (!f) return;
    for (int i = 0; i < NL; i++) if (fscanf(f, "%d", &bestMs[i]) != 1) break;
    if (fscanf(f, "%d", &deathsTotal) != 1) deathsTotal = 0;
    fclose(f);
    for (int i = 0; i < NL; i++) if (bestMs[i] > 0) medalBest[i] = std::max(medalBest[i], medalFor(i, bestMs[i]));   // records anteriores
}
static bool noSave = false;
static void saveProgress() {
    if (noSave) return;
    if (FILE* f = fopen(savePath().c_str(), "w")) {
        for (int i = 0; i < NL; i++) fprintf(f, "%d\n", bestMs[i]);
        fprintf(f, "%d\n", deathsTotal);
        fclose(f);
    }
    if (FILE* g = fopen(medalPath().c_str(), "w")) {
        for (int i = 0; i < NL; i++) fprintf(g, "%d %d %d\n", medalBest[i], fragBest[i], perfectBest[i]);
        fclose(g);
    }
    if (FILE* h = fopen(scorePath().c_str(), "w")) {
        fprintf(h, "total %d\n", totalScore());
        for (int i = 0; i < NL; i++) fprintf(h, "nivel %d %d\n", i + 1, scoreBest[i]);
        fclose(h);
    }
}
static bool unlocked(int i) { return i == 0 || bestMs[i - 1] > 0; }

// ---------------------------------------------------------------------
//  Colisiones con el mapa
// ---------------------------------------------------------------------
static bool solidAt(int c, int r) {
    if (c < 0 || c >= LWc || r < 0) return true;
    if (r >= LH) return false;
    char ch = grid[r][c];
    if (ch == '#' || ch == 'L' || ch == 'T') return true;
    if (ch == 'C') return crumbleS[r][c] != 2;
    return false;
}
static bool rectSolid(float x, float y, float w, float h) {
    int c0 = (int)floorf(x / TS), c1 = (int)floorf((x + w - 0.01f) / TS);
    int r0 = (int)floorf(y / TS), r1 = (int)floorf((y + h - 0.01f) / TS);
    for (int r = r0; r <= r1; r++) for (int c = c0; c <= c1; c++) if (solidAt(c, r)) return true;
    return false;
}
static void touchCrumble(float x, float y, float w, float h) {
    int c0 = (int)floorf(x / TS), c1 = (int)floorf((x + w - 0.01f) / TS);
    int r0 = (int)floorf(y / TS), r1 = (int)floorf((y + h - 0.01f) / TS);
    for (int r = r0; r <= r1; r++) for (int c = c0; c <= c1; c++)
        if (r >= 0 && r < LH && c >= 0 && c < LWc && grid[r][c] == 'C' && crumbleS[r][c] == 0) {
            crumbleS[r][c] = 1; crumbleT[r][c] = 0.38f;
        }
}

// ---------------------------------------------------------------------
//  Peligros que dependen solo del tiempo (sierras y laseres)
// ---------------------------------------------------------------------
static float triPos(float p0, float a, float b, float v, float t) {
    float L = b - a;
    if (L <= 0) return p0;
    float s0 = v > 0 ? p0 - a : 2 * L - (p0 - a);
    float s = pmod(s0 + fabsf(v) * t, 2 * L);
    return s < L ? a + s : a + 2 * L - s;
}
static void updateSaws(float t) {
    for (Saw& s : saws) {
        if (s.type == SAW_H) s.x = triPos(s.x0, s.a, s.b, s.v, t);
        else if (s.type == SAW_V) s.y = triPos(s.y0, s.a, s.b, s.v, t);
        else if (s.type == SAW_ORBIT) { s.x = s.x0 + cosf(s.ph + s.w * t) * s.R; s.y = s.y0 + sinf(s.ph + s.w * t) * s.R; }
    }
}
static int laserState(const Laser& l, float t) {      // 0 apagado, 1 aviso, 2 encendido
    float p = pmod(t + l.ph * LASER_P, LASER_P);
    if (p < LASER_ON) return 2;
    if (p > LASER_P - LASER_WARN) return 1;
    return 0;
}
static int laserBottom(const Laser& l) {
    int r = l.r + 1;
    while (r < LH && !solidAt(l.c, r)) r++;
    return r;
}
static float turretCharge(const Turret& t, float time) { return pmod(time + t.ph * t.P, t.P) / t.P; }
// recorre los proyectiles activos de una torreta (posicion en el mundo y progreso 0..1)
template <typename F> static void forShots(const Turret& t, float time, F f) {
    float base = time + t.ph * t.P, maxAge = t.range / SHOT_V;
    for (int k = (int)floorf(base / t.P); k >= 0; k--) {
        float age = base - k * t.P;
        if (age > maxAge) break;
        if (k * t.P - t.ph * t.P < 0) break;
        float d = 8.f + age * SHOT_V;
        f(t.c * 16 + 8.f + t.dx * d, t.r * 16 + 8.f + t.dy * d, age / maxAge);
    }
}
struct DripState { float y; int phase; float a; };   // fase 0 colgando (a = crecimiento), 1 temblando, 2 cayendo, 3 rota
static DripState dripState(const Drip& d, float time) {
    float p = pmod(time + d.ph * d.P, d.P), y0 = d.r * 16.f;
    if (p < d.P - 1.2f) return { y0, 0, std::min(1.f, p / 0.3f) };
    if (p < d.P - 0.9f) return { y0, 1, 1.f };
    float a = p - (d.P - 0.9f), off = 0.5f * DRIP_G * a * a;
    if (off < d.fall) return { y0 + off, 2, a };
    return { y0 + d.fall, 3, a - sqrtf(2 * d.fall / DRIP_G) };
}

// ---------------------------------------------------------------------
//  Particulas
// ---------------------------------------------------------------------
static void burst(float x, float y, int n, const uint32_t* cols, int nc, float sp, float grav, int kind, float life) {
    if (simMode) return;
    for (int i = 0; i < n; i++) {
        float a = frand() * 2 * PI, s = sp * (0.25f + frand() * 0.75f);
        Particle p{ x, y, cosf(a) * s, sinf(a) * s - sp * 0.3f, life * (0.6f + frand() * 0.4f), 0, 1.f + frand() * 2.f, grav, cols[rand() % nc], kind };
        p.max = p.life;
        parts.push_back(p);
    }
}
static void dust(float x, float y, int n) {
    if (simMode) return;
    static const uint32_t c[] = { 0xffffff, 0xe8dcff };
    for (int i = 0; i < n; i++) {
        Particle p{ x + (frand() - 0.5f) * 8, y, (frand() - 0.5f) * 60, -frand() * 40, 0.3f, 0.3f, 1.5f, 0, c[i & 1], 0 };
        parts.push_back(p);
    }
}

static void ring(float x, float y, uint32_t c, float R) {
    if (simMode) return;
    Particle p{ x, y, 0, 0, 0.32f, 0.32f, R, 0, c, 3 };
    parts.push_back(p);
}

// ---------------------------------------------------------------------
//  Cadenas (coletas y bufanda)
// ---------------------------------------------------------------------
static void chainReset(Chain& c, float ax, float ay) {
    for (int i = 0; i < c.n; i++) { c.x[i] = c.ox[i] = ax; c.y[i] = c.oy[i] = ay + i * c.seg; }
}
static void chainStep(Chain& c, float ax, float ay, float grav, float wind) {
    c.x[0] = c.ox[0] = ax; c.y[0] = c.oy[0] = ay;
    for (int i = 1; i < c.n; i++) {
        float vx = (c.x[i] - c.ox[i]) * 0.9f, vy = (c.y[i] - c.oy[i]) * 0.9f;
        c.ox[i] = c.x[i]; c.oy[i] = c.y[i];
        c.x[i] += vx + wind; c.y[i] += vy + grav;
    }
    for (int it = 0; it < 3; it++)
        for (int i = 1; i < c.n; i++) {
            float dx = c.x[i] - c.x[i - 1], dy = c.y[i] - c.y[i - 1];
            float d = sqrtf(dx * dx + dy * dy) + 1e-4f, k = (d - c.seg) / d;
            c.x[i] -= dx * k; c.y[i] -= dy * k;
        }
}
static void anchorWorld(float fx, float fy, int face, float sx, float sy, float lx, float ly, float& wx, float& wy) {
    wx = fx + (face > 0 ? lx : -lx) * sx; wy = fy + ly * sy;
}
static void updateChains(float fx, float fy, int face, float sx, float sy, float speed) {
    float ax, ay;
    float wind = -face * (0.02f + fabsf(speed) * 0.0006f);
    anchorWorld(fx, fy, face, sx, sy, -5, -19, ax, ay); chainStep(tailA, ax, ay, 0.05f, wind);
    anchorWorld(fx, fy, face, sx, sy, -4, -21, ax, ay); chainStep(tailB, ax, ay, 0.05f, wind);
    anchorWorld(fx, fy, face, sx, sy, -2, -10, ax, ay); chainStep(scarf, ax, ay, 0.03f, wind * 1.4f);
}
static void resetChains(float fx, float fy, int face) {
    float ax, ay;
    anchorWorld(fx, fy, face, 1, 1, -5, -19, ax, ay); chainReset(tailA, ax, ay);
    anchorWorld(fx, fy, face, 1, 1, -4, -21, ax, ay); chainReset(tailB, ax, ay);
    anchorWorld(fx, fy, face, 1, 1, -2, -10, ax, ay); chainReset(scarf, ax, ay);
}

// ---------------------------------------------------------------------
//  Camara
// ---------------------------------------------------------------------
static void updateCamera(float dt, bool snap) {
    float maxc = std::max(0.f, (float)(LWc * TS - VW));
    float target = clampf(pl.x + PW / 2 - VW * 0.42f + pl.face * 28.f, 0, maxc);
    if (snap) camX = target; else camX += (target - camX) * std::min(1.f, dt * 5.f);
    camX = clampf(camX, 0, maxc);
}

// ---------------------------------------------------------------------
//  Cargar / reiniciar nivel
// ---------------------------------------------------------------------
static void resetRun() {
    pl = {};
    pl.x = startX; pl.y = startY; pl.face = 1; pl.alive = true; pl.sx = pl.sy = 1; pl.canDash = true;
    for (int r = 0; r < LH; r++) for (int c = 0; c < LWc; c++) { crumbleS[r][c] = 0; crumbleT[r][c] = 0; springT[r][c] = 0; }
    for (Frag& f : frags) f.got = false;
    fragsRun = 0;
    comboN = comboMax = runStyle = 0; popups.clear();
    trail.clear();
    levelTime = 0;
    updateSaws(0);
    resetChains(pl.x + PW / 2, pl.y + PH, 1);
    updateCamera(0, true);
}
static void buildLevel(int i) {
    const LevelDef& L = LEVELS[i];
    LWc = std::min(L.W, MAXW);
    saws.clear(); lasers.clear(); turrets.clear(); drips.clear(); frags.clear();
    for (int r = 0; r < LH; r++) for (int c = 0; c < MAXW; c++) grid[r][c] = '.';
    for (int c = 0; c < LWc; c++) grid[0][c] = '#';
    for (int r = 0; r < LH; r++) { grid[r][0] = '#'; grid[r][LWc - 1] = '#'; }
    LB b; L.build(b);
    for (int r = 0; r < LH; r++) for (int c = 0; c < LWc; c++) {
        char ch = grid[r][c];
        if (ch == 'P') { startX = c * TS + 3.f; startY = r * TS + 2.f; grid[r][c] = '.'; }
        else if (ch == 'G') { goalX = c * TS + 8.f; goalY = (r + 1) * (float)TS; grid[r][c] = '.'; }
    }
    auto blocks = [](int c, int r) { if (c < 0 || c >= LWc || r < 0 || r >= LH) return true; char ch = grid[r][c]; return ch == '#' || ch == 'L' || ch == 'T' || ch == 'C'; };
    for (Turret& t : turrets) {
        int c = t.c + t.dx, r = t.r + t.dy, n = 0;
        while (!blocks(c, r)) { c += t.dx; r += t.dy; n++; }
        t.range = n * 16.f + 4.f;
    }
    for (Drip& d : drips) {
        int r = d.r + 1;
        while (!blocks(d.c, r)) r++;
        d.fall = (r - d.r) * 16.f - 14.f;
    }
}
static void loadLevel(int i) {
    curLevel = i;
    buildLevel(i);
    applyLevelTheme(i);
    parts.clear();
    musicTheme = LEVELS[i].theme;
    deathsLevel = 0;
    bannerT = 1.8f;
    hitstopT = slowT = 0;
    resetRun();
    state = ST_PLAY;
}

// ---------------------------------------------------------------------
//  ENTRADA (teclado + mando XInput)
// ---------------------------------------------------------------------
static bool kd[256], kp[256];
typedef DWORD(WINAPI* XInputGetStateFn)(DWORD, XINPUT_STATE*);
static XInputGetStateFn xget = nullptr;
static WORD padNow = 0, padPrev = 0;
static const WORD PAD_L = 0x0001, PAD_R = 0x0002, PAD_U = 0x0004, PAD_D = 0x0008, PAD_JUMP = 0x0010, PAD_BACK = 0x0020,
                  PAD_START = 0x0040, PAD_RESET = 0x0080, PAD_DASH = 0x0100;

static void pollPad() {
    padPrev = padNow; padNow = 0;
    if (!xget) return;
    XINPUT_STATE s = {};
    if (xget(0, &s) != ERROR_SUCCESS) return;
    WORD b = s.Gamepad.wButtons; SHORT lx = s.Gamepad.sThumbLX, ly = s.Gamepad.sThumbLY;
    if ((b & XINPUT_GAMEPAD_DPAD_LEFT) || lx < -14000) padNow |= PAD_L;
    if ((b & XINPUT_GAMEPAD_DPAD_RIGHT) || lx > 14000) padNow |= PAD_R;
    if ((b & XINPUT_GAMEPAD_DPAD_UP) || ly > 14000) padNow |= PAD_U;
    if ((b & XINPUT_GAMEPAD_DPAD_DOWN) || ly < -14000) padNow |= PAD_D;
    if (b & (XINPUT_GAMEPAD_A | XINPUT_GAMEPAD_X)) padNow |= PAD_JUMP;
    if (b & XINPUT_GAMEPAD_B) padNow |= PAD_BACK;
    if (b & XINPUT_GAMEPAD_START) padNow |= PAD_START;
    if (b & (XINPUT_GAMEPAD_BACK | XINPUT_GAMEPAD_Y)) padNow |= PAD_RESET;
    if (b & (XINPUT_GAMEPAD_RIGHT_SHOULDER | XINPUT_GAMEPAD_LEFT_SHOULDER) || s.Gamepad.bRightTrigger > 120) padNow |= PAD_DASH;
}
static bool padP(WORD m) { return (padNow & m) && !(padPrev & m); }
static bool heldL() { return kd[VK_LEFT] || kd['A'] || (padNow & PAD_L); }
static bool heldR() { return kd[VK_RIGHT] || kd['D'] || (padNow & PAD_R); }
static bool heldJump() { return kd[VK_SPACE] || kd['Z'] || kd['W'] || kd[VK_UP] || kd['K'] || (padNow & PAD_JUMP); }
static bool pJump() { return kp[VK_SPACE] || kp['Z'] || kp['W'] || kp[VK_UP] || kp['K'] || padP(PAD_JUMP); }
static bool pConfirm() { return kp[VK_RETURN] || kp[VK_SPACE] || kp['Z'] || padP(PAD_JUMP) || padP(PAD_START); }
static bool pBack() { return kp[VK_ESCAPE] || padP(PAD_BACK) || padP(PAD_START); }
static bool pRestart() { return kp['R'] || padP(PAD_RESET); }
static bool pLeft() { return kp[VK_LEFT] || kp['A'] || padP(PAD_L); }
static bool pRight() { return kp[VK_RIGHT] || kp['D'] || padP(PAD_R); }
static bool pUp() { return kp[VK_UP] || kp['W'] || padP(PAD_U); }
static bool pDown() { return kp[VK_DOWN] || kp['S'] || padP(PAD_D); }
static bool pDash() { return kp['X'] || kp['C'] || kp['J'] || kp['L'] || kp[VK_SHIFT] || padP(PAD_DASH); }

// =====================================================================
//  LOGICA
// =====================================================================
static void popup(float x, float y, const char* t, uint32_t c, int px = 18) {
    if (simMode) return;
    int stack = 0;
    for (const Popup& q : popups) if (q.max - q.life < 0.45f) stack++;
    Popup p{ x, y - stack * 13.f, 0.9f, 0.9f, {}, c, px };
    strncpy(p.t, t, sizeof(p.t) - 1);
    popups.push_back(p);
}
static float comboMult() { return std::min(5.f, 1.f + 0.5f * std::max(0, comboN - 1)); }
// cada accion encadenada sin tocar el suelo sube el combo y da puntos de estilo multiplicados
static void addCombo(const char* label, int base) {
    if (simMode) return;
    comboN++; comboMax = std::max(comboMax, comboN); comboPulse = 0.25f;
    int pts = (int)lroundf(base * comboMult());
    runStyle += pts;
    char b[40]; sprintf(b, "%s +%d", label, pts);
    popup(pl.x + PW / 2, pl.y - 6, b, comboN >= 4 ? 0xffd98a : (comboN >= 2 ? 0x7ff3ff : 0xffffff), comboN >= 4 ? 20 : 16);
}
static void endCombo() {
    if (simMode || comboN == 0) return;
    if (comboN >= 3) {
        int bonus = comboN * 50;
        runStyle += bonus;
        char b[40]; sprintf(b, "¡Combo x%d! +%d", comboN, bonus);
        popup(pl.x + PW / 2, pl.y - 20, b, 0xff8fc4, 22);
        ring(pl.x + PW / 2, pl.y + PH / 2, 0xff8fc4, 26);
    }
    comboN = 0;
}

static void die() {
    if (!pl.alive) return;
    pl.alive = false;
    state = ST_DEAD; deadT = 0.42f;
    if (simMode) return;
    deathsLevel++; deathsTotal++;
    addShake(7.f, 0.32f); flashT = 0.07f;
    hitstopT = 0.07f; slowT = 0.26f;
    float cx = pl.x + PW / 2, cy = pl.y + PH / 2;
    static const uint32_t cols[] = { 0xff5fa2, 0xff8fc4, 0xffe0cc, 0x2c3a8c, 0xff3b4e, 0xffffff };
    burst(cx, cy, 46, cols, 6, 260.f, 700.f, 0, 0.9f);
    static const uint32_t ink[] = { 0x1b1230, 0x2a1838, 0x0b0814 };
    burst(cx, cy, 14, ink, 3, 200.f, 500.f, 0, 1.1f);
    static const uint32_t sp[] = { 0xffffff, 0xffd84a };
    burst(cx, cy, 14, sp, 2, 180.f, 0.f, 1, 0.4f);
    ring(cx, cy, 0xffffff, 30); ring(cx, cy, 0xff6fae, 18);
    playSfx(S_DIE);
}
static void win() {
    state = ST_WIN; winT = 0;
    if (simMode) return;
    lastTimeMs = (int)(levelTime * 1000);
    newRecord = bestMs[curLevel] == 0 || lastTimeMs < bestMs[curLevel];
    if (newRecord) bestMs[curLevel] = lastTimeMs;
    winMedal = medalFor(curLevel, lastTimeMs); winShown = 0;
    winPerfect = fragsRun == (int)frags.size() && deathsLevel == 0;
    newMedal = winMedal > medalBest[curLevel];
    medalBest[curLevel] = std::max(medalBest[curLevel], winMedal);
    fragBest[curLevel] = std::max(fragBest[curLevel], fragsRun);
    if (winPerfect) perfectBest[curLevel] = 1;
    endCombo();
    {   // puntos del nivel
        float t = levelTime;
        int timeBonus = (int)std::max(0.f, (SILVER_T[curLevel] - t) * 100.f);
        lastScore = 1000 + timeBonus + fragsRun * 500 + (winPerfect ? 1500 : 0) + runStyle - deathsLevel * 100;
        lastScore = std::max(100, lastScore);
        newScoreRec = lastScore > scoreBest[curLevel];
        int prevTotal = totalBest;
        if (newScoreRec) scoreBest[curLevel] = lastScore;
        totalBest = totalScore();
        newTotalRec = newScoreRec && prevTotal > 0 && totalBest > prevTotal;
        scoreFx = false;
    }
    saveProgress();
    static const uint32_t cols[] = { 0xffd84a, 0xff5fa2, 0x3cf0ff, 0xffffff };
    burst(goalX, goalY - 10, 50, cols, 4, 220.f, 300.f, 0, 1.4f);
    ring(goalX, goalY - 10, 0xffd98a, 40);
    addShake(3.f, 0.15f);
    playSfx(S_WIN);
}

static bool spikeHit(int c, int r) {
    char ch = grid[r][c];
    float x = c * (float)TS, y = r * (float)TS, hx, hy, hw, hh;
    switch (ch) {
        case '^': hx = x + 2; hy = y + 9; hw = 12; hh = 7; break;
        case 'v': hx = x + 2; hy = y;     hw = 12; hh = 7; break;
        case '>': hx = x;     hy = y + 2; hw = 7;  hh = 12; break;
        case '<': hx = x + 9; hy = y + 2; hw = 7;  hh = 12; break;
        default: return false;
    }
    return pl.x < hx + hw && pl.x + PW > hx && pl.y < hy + hh && pl.y + PH > hy;
}

static void updateCrumbles(float dt) {
    for (int r = 0; r < LH; r++) for (int c = 0; c < LWc; c++) {
        if (springT[r][c] > 0) springT[r][c] -= dt;
        if (grid[r][c] == 'D') { if (crumbleS[r][c] == 2 && (crumbleT[r][c] -= dt) <= 0) crumbleS[r][c] = 0; continue; }
        if (grid[r][c] != 'C') continue;
        if (crumbleS[r][c] == 1) {
            crumbleT[r][c] -= dt;
            if (crumbleT[r][c] <= 0) {
                crumbleS[r][c] = 2; crumbleT[r][c] = 2.4f;
                static const uint32_t cols[] = { 0x9a6440, 0x6b4128, 0xc28a5a };
                burst(c * TS + 8.f, r * TS + 8.f, 10, cols, 3, 90.f, 600.f, 0, 0.6f);
                if (!simMode) playSfx(S_CRUMBLE);
            }
        } else if (crumbleS[r][c] == 2) {
            crumbleT[r][c] -= dt;
            if (crumbleT[r][c] <= 0) {
                float bx = c * (float)TS, by = r * (float)TS;
                bool overlap = pl.alive && pl.x < bx + TS && pl.x + PW > bx && pl.y < by + TS && pl.y + PH > by;
                if (!overlap) crumbleS[r][c] = 0;
            }
        }
    }
}

static void playerStep(float dt) {
    int dir = (heldR() ? 1 : 0) - (heldL() ? 1 : 0);
    // --- dash (impulso horizontal; se recarga al tocar el suelo o un cristal) ---
    pl.dbuf -= dt;
    if (pl.ground && pl.dashT <= 0) pl.canDash = true;
    if (pl.dbuf > 0 && pl.canDash && pl.dashT <= 0) {
        pl.ddir = dir ? dir : pl.face; pl.face = pl.ddir;
        pl.dashT = DASH_T; pl.canDash = false; pl.dbuf = 0; pl.jumping = false; pl.lock = 0;
        pl.vx = pl.ddir * DASH_V; pl.vy = 0; pl.sx = 1.4f; pl.sy = 0.72f;
        addCombo("Dash", 20);
        if (!simMode) {
            addShake(2.5f, 0.1f); playSfx(S_DASH);
            ring(pl.x + PW / 2, pl.y + PH / 2, 0xffffff, 20);
            static const uint32_t c[] = { 0xffffff, 0xff8fc4, 0x9fe8ff };
            burst(pl.x + PW / 2, pl.y + PH / 2, 12, c, 3, 160.f, 0.f, 1, 0.3f);
        }
    }
    bool dashing = pl.dashT > 0;
    if (dashing) {
        pl.dashT -= dt; pl.vx = pl.ddir * DASH_V; pl.vy = 0;
        if (pl.dashT <= 0) pl.vx = pl.ddir * MAXRUN;
    } else {
        // --- horizontal ---
        float acc = pl.ground ? (dir ? ACC_G : DEC_G) : (dir ? ACC_A : DEC_A);
        if (pl.lock > 0) { pl.lock -= dt; acc *= 0.25f; }
        if (dir) {
            if (pl.vx * dir < 0) acc *= 1.6f;
            pl.vx += dir * acc * dt;
            pl.vx = clampf(pl.vx, -MAXRUN, MAXRUN);
            if (pl.lock <= 0) pl.face = dir;
        } else {
            float d = acc * dt;
            pl.vx = fabsf(pl.vx) <= d ? 0 : pl.vx - (pl.vx > 0 ? d : -d);
        }
    }
    // --- paredes ---
    pl.wall = 0;
    if (!pl.ground) {
        if (rectSolid(pl.x - 1, pl.y + 2, 1, PH - 4)) pl.wall = -1;
        else if (rectSolid(pl.x + PW, pl.y + 2, 1, PH - 4)) pl.wall = 1;
    }
    if (pl.wall) { pl.wcoy = 0.08f; pl.lastWall = pl.wall; touchCrumble(pl.wall < 0 ? pl.x - 1 : pl.x + PW, pl.y + 2, 1, PH - 4); }
    else pl.wcoy -= dt;
    // --- salto ---
    pl.coyote = pl.ground ? COYOTE : pl.coyote - dt;
    pl.jbuf -= dt;
    if (pl.jbuf > 0) {
        if (pl.coyote > 0) {
            pl.vy = -JUMP_V; pl.coyote = 0; pl.jbuf = 0; pl.jumping = true; pl.ground = false; pl.dashT = 0;
            pl.sx = 0.75f; pl.sy = 1.3f;
            dust(pl.x + PW / 2, pl.y + PH, 5);
            if (!simMode) playSfx(S_JUMP);
        } else if (pl.wcoy > 0) {
            pl.vy = -WJ_VY; pl.vx = -pl.lastWall * WJ_VX; pl.lock = WJ_LOCK; pl.face = -pl.lastWall;
            pl.wcoy = 0; pl.jbuf = 0; pl.jumping = true; pl.dashT = 0;
            pl.sx = 0.8f; pl.sy = 1.25f;
            static const uint32_t c[] = { 0xffffff, 0xffd84a };
            float wx = pl.lastWall > 0 ? pl.x + PW : pl.x;
            burst(wx, pl.y + PH / 2, 8, c, 2, 90.f, 0.f, 1, 0.25f);
            ring(wx, pl.y + PH / 2, 0xffffff, 12);
            addCombo("Pared", 25);
            if (!simMode) playSfx(S_WALL);
        }
    }
    if (pl.jumping && !heldJump() && pl.vy < 0) { pl.vy *= 0.45f; pl.jumping = false; }
    if (pl.vy >= 0) pl.jumping = false;
    // --- gravedad ---
    if (pl.dashT <= 0) pl.vy += GRAV * (pl.vy > 0 ? 1.12f : 1.f) * dt;
    float maxf = MAXFALL;
    if (pl.wall && dir == pl.wall && pl.vy > 0) {
        maxf = WALLSLIDE;
        if (!simMode && frand() < 0.25f) {
            static const uint32_t c[] = { 0xffffff };
            burst(pl.wall > 0 ? pl.x + PW : pl.x, pl.y + 2, 1, c, 1, 20.f, 0.f, 1, 0.2f);
        }
    }
    if (pl.vy > maxf) pl.vy = std::max(maxf, pl.vy - 2600.f * dt);
    // --- mover X ---
    float nx = pl.x + pl.vx * dt;
    if (rectSolid(nx, pl.y, PW, PH)) {
        if (pl.vx > 0) nx = floorf((nx + PW) / TS) * TS - PW; else nx = (floorf(nx / TS) + 1) * TS;
        pl.vx = 0;
    }
    pl.x = nx;
    // --- mover Y (con correccion de esquinas al chocar con la cabeza) ---
    bool wasG = pl.ground;
    float vyIn = pl.vy;
    pl.ground = false;
    float ny = pl.y + pl.vy * dt;
    if (rectSolid(pl.x, ny, PW, PH)) {
        bool fixed = false;
        if (pl.vy < 0)
            for (int o = 1; o <= 4 && !fixed; o++)
                for (int sgn = -1; sgn <= 1; sgn += 2)
                    if (!rectSolid(pl.x + sgn * o, ny, PW, PH) && !rectSolid(pl.x + sgn * o, pl.y, PW, PH)) { pl.x += sgn * o; fixed = true; break; }
        if (!fixed) {
            if (pl.vy > 0) { ny = floorf((ny + PH) / TS) * TS - PH; pl.ground = true; }
            else ny = (floorf(ny / TS) + 1) * TS;
            pl.vy = 0;
        }
    }
    pl.y = ny;
    if (pl.ground) touchCrumble(pl.x, pl.y + PH, PW, 1);
    if (pl.ground && !wasG) {
        pl.sx = 1.3f; pl.sy = 0.72f; dust(pl.x + PW / 2, pl.y + PH, 4);
        if (!simMode) {
            playSfx(S_LAND);
            if (vyIn > 380.f) {
                addShake(1.5f + (vyIn - 380.f) / 90.f, 0.12f);
                dust(pl.x + PW / 2 - 6, pl.y + PH, 4); dust(pl.x + PW / 2 + 6, pl.y + PH, 4);
                ring(pl.x + PW / 2, pl.y + PH, 0xe8f0ff, 14);
            }
        }
    }
    if (pl.ground && pl.dashT <= 0) endCombo();
    pl.sx += (1 - pl.sx) * std::min(1.f, dt * 14); pl.sy += (1 - pl.sy) * std::min(1.f, dt * 14);
    pl.anim += fabsf(pl.vx) * dt * 0.09f;
    if (!simMode && pl.ground && fabsf(pl.vx) > MAXRUN * 0.95f && frand() < 0.12f) dust(pl.x + PW / 2 - pl.face * 4, pl.y + PH, 1);
    if (!simMode) {   // estela
        pl.trailT -= dt;
        bool fast = pl.dashT > 0 || fabsf(pl.vx) > MAXRUN * 1.05f || pl.vy < -SPRING_V * 0.6f;
        if (fast && pl.trailT <= 0) { trail.push_back({ pl.x + PW / 2, pl.y + PH, pl.face, 0.22f }); pl.trailT = pl.dashT > 0 ? 0.012f : 0.03f; }
    }

    int c0 = (int)floorf(pl.x / TS), c1 = (int)floorf((pl.x + PW - 0.01f) / TS);
    int r0 = (int)floorf(pl.y / TS), r1 = (int)floorf((pl.y + PH - 0.01f) / TS);
    // --- muelles y cristales ---
    for (int r = std::max(0, r0); r <= std::min(LH - 1, r1); r++)
        for (int c = std::max(0, c0); c <= std::min(LWc - 1, c1); c++) {
            if (grid[r][c] == 'B' && pl.vy >= 0 && pl.y + PH > r * TS + 9 && pl.x + PW > c * TS + 2 && pl.x < c * TS + 14) {
                pl.vy = -SPRING_V; pl.jumping = false; pl.ground = false; pl.coyote = 0; pl.dashT = 0;
                pl.sx = 0.65f; pl.sy = 1.45f; springT[r][c] = 0.3f;
                static const uint32_t col[] = { 0xffd84a, 0xffffff };
                burst(c * TS + 8.f, r * TS + 12.f, 10, col, 2, 120.f, 300.f, 1, 0.35f);
                ring(c * TS + 8.f, r * TS + 12.f, 0xffd84a, 18);
                addShake(2.f, 0.1f);
                addCombo("Muelle", 20);
                if (!simMode) playSfx(S_SPRING);
            }
            if (grid[r][c] == 'D' && crumbleS[r][c] == 0 && !pl.canDash) {
                pl.canDash = true; crumbleS[r][c] = 2; crumbleT[r][c] = 2.5f;
                static const uint32_t col[] = { 0x9fe8ff, 0xffffff };
                burst(c * TS + 8.f, r * TS + 8.f, 12, col, 2, 120.f, 0.f, 1, 0.35f);
                ring(c * TS + 8.f, r * TS + 8.f, 0x9fe8ff, 16);
                addCombo("Cristal", 30);
                if (!simMode) playSfx(S_CRYSTAL);
            }
        }
    // --- fragmentos de luz ---
    for (Frag& f : frags)
        if (!f.got && fabsf(pl.x + PW / 2 - f.x) < 11 && fabsf(pl.y + PH / 2 - f.y) < 13) {
            f.got = true; fragsRun++;
            if (!simMode) {
                static const uint32_t col[] = { 0xffd98a, 0xfff6dc, 0xffffff };
                burst(f.x, f.y, 18, col, 3, 150.f, 0.f, 1, 0.5f);
                ring(f.x, f.y, 0xffd98a, 26);
                addShake(1.5f, 0.08f);
                playSfx(S_FRAG);
                addCombo("Luz", 150);
            }
        }
    // --- peligros ---
    if (pl.y > LH * TS + 8) { die(); return; }
    for (int r = std::max(0, r0); r <= std::min(LH - 1, r1); r++)
        for (int c = std::max(0, c0); c <= std::min(LWc - 1, c1); c++)
            if (spikeHit(c, r)) { die(); return; }
    for (const Saw& s : saws) {
        float qx = clampf(s.x, pl.x, pl.x + PW), qy = clampf(s.y, pl.y, pl.y + PH);
        float dx = s.x - qx, dy = s.y - qy;
        if (dx * dx + dy * dy < SAW_R * SAW_R) { die(); return; }
    }
    for (const Laser& l : lasers) {
        if (laserState(l, levelTime) != 2) continue;
        float bx = l.c * TS + 8.f, top = (l.r + 1) * (float)TS, bot = laserBottom(l) * (float)TS;
        if (pl.x < bx + 2 && pl.x + PW > bx - 2 && pl.y < bot && pl.y + PH > top) { die(); return; }
    }
    for (const Turret& t : turrets) {
        bool hit = false;
        forShots(t, levelTime, [&](float x, float y, float) {
            float qx = clampf(x, pl.x, pl.x + PW), qy = clampf(y, pl.y, pl.y + PH);
            if ((x - qx) * (x - qx) + (y - qy) * (y - qy) < SHOT_R * SHOT_R) hit = true;
        });
        if (hit) { die(); return; }
    }
    for (const Drip& d : drips) {
        DripState ds = dripState(d, levelTime);
        if (ds.phase == 3 || (ds.phase == 0 && ds.a < 0.6f)) continue;
        float hx = d.c * 16 + 5.f, hy = ds.y;
        if (pl.x < hx + 6 && pl.x + PW > hx && pl.y < hy + 13 && pl.y + PH > hy) { die(); return; }
    }
    // --- meta ---
    if (pl.x < goalX + 6 && pl.x + PW > goalX - 6 && pl.y < goalY && pl.y + PH > goalY - 14 && (!simMode || simTouch || pl.ground || pl.wall)) win();
}

static void updateParticles(float dt) {
    for (Particle& p : parts) { p.life -= dt; p.vy += p.grav * dt; p.x += p.vx * dt; p.y += p.vy * dt; p.vx *= 0.995f; }
    parts.erase(std::remove_if(parts.begin(), parts.end(), [](const Particle& p) { return p.life <= 0; }), parts.end());
}

// =====================================================================
//  DIBUJO  (estilo pintado: siluetas con tinta, niebla y luz suave)
// =====================================================================
static inline float wsx(float x) { return (x - camX) * SC + shx; }
static inline float wsy(float y) { return y * SC + OY + shy; }

static void updateAmbient(float dt, int theme) {
    for (int i = 0; i < 90; i++) {
        Amb& a = amb[i];
        if (xmas) { a.x += (-22.f + sinf(gtime * 0.9f + a.p) * 22.f) * dt * a.s; a.y += 46.f * dt * a.s; }
        else if (theme == 0) { a.x += (-30.f + sinf(gtime * 1.1f + a.p) * 26.f) * dt * a.s; a.y += 34.f * dt * a.s; }
        else { a.x += -170.f * dt * a.s; a.y += 950.f * dt * a.s; }
        if (a.y > SH + 30) { a.y = -30; a.x = frand() * (SW + 300); }
        if (a.x < -40) a.x += SW + 80;
    }
}

// ---------------------------------------------------------------------
//  Fondos
// ---------------------------------------------------------------------
static void skyFill(const Theme& T) {
    for (int y = 0; y < SH; y++) {
        float t = y / (float)(SH - 1);
        uint32_t c = t < 0.62f ? lerpc(T.skyTop, T.skyMid, t / 0.62f) : lerpc(T.skyMid, T.skyHor, (t - 0.62f) / 0.38f);
        uint32_t* r = FB + (size_t)y * SW;
        for (int x = 0; x < SW; x++) r[x] = c;
    }
}
static void ridge(float off, float base, float a1, float f1, float a2, float f2, uint32_t col) {
    for (int x = 0; x < SW; x++) {
        float wx = x + off;
        float h = base + sinf(wx * f1) * a1 + sinf(wx * f2 + 1.3f) * a2 + sinf(wx * f1 * 2.7f + 0.4f) * a1 * 0.22f;
        int y0 = (int)floorf(h);
        BL(x, y0, col, 1.f - (h - y0));
        for (int y = std::max(0, y0 + 1); y < SH; y++) FB[(size_t)y * SW + x] = col;
    }
}
static void bambooLayer(float cam, float par, float spacing, float w, uint32_t col, uint32_t node, float topMin, float topVar,
                        int seed, float leaf) {
    float off = cam * SC * par;
    int first = (int)floorf(off / spacing) - 1, count = (int)(SW / spacing) + 3;
    for (int k = 0; k < count; k++) {
        int i = first + k;
        float bx = i * spacing + hf(i, seed) * spacing * 0.55f - off;
        float ww = w * (0.75f + 0.5f * hf(i, seed + 2));
        int top = (int)(topMin + hf(i, seed + 1) * topVar);
        float ph = i * 1.7f + seed, sw = sinf(gtime * 0.55f + ph), nodeOff = hf(i, seed + 3) * 70.f;
        for (int y = std::max(0, top); y < SH; y++) {
            float cx = bx + sw * (1.f - y / (float)SH) * ww * 0.9f;
            bool isNode = fmodf(y - top + nodeOff, 74.f) < 3.f;
            float hw = ww * 0.5f + (isNode ? 1.f : 0.f);
            hspan(cx - hw, cx + hw, y, isNode ? node : col, 1.f);
        }
        if (top > 0) {
            float cxTop = bx + sw * (1.f - top / (float)SH) * ww * 0.9f;
            caps(cxTop, (float)top, cxTop + sw * 2.f, top - ww * 1.4f, ww * 0.5f, 0.6f, col);
        }
        if (leaf > 0) {
            for (int n = 0; n < 7; n++) {
                float ny = top + 40 + n * 74.f + nodeOff;
                if (ny > SH - 30) break;
                if (hf(i * 13 + n, seed) < 0.45f) continue;
                float cx = bx + sw * (1.f - ny / SH) * ww * 0.9f;
                float d = hf(n, i + seed) > 0.5f ? 1.f : -1.f;
                float rot = d * (0.35f + 0.18f * sinf(gtime * 0.9f + ph + n));
                float L = leaf * (0.8f + 0.5f * hf(n, i));
                ellip(cx + d * L * 0.9f, ny + L * 0.3f, L, L * 0.2f, rot, col);
                if (hf(n + 7, i) > 0.5f) ellip(cx + d * L * 0.75f, ny + L * 0.62f, L * 0.8f, L * 0.17f, rot + d * 0.45f, col);
            }
        }
    }
}
static void lightShafts(float off, uint32_t col, float al) {
    int ymax = (int)(SH * 0.85f);
    for (int k = 0; k < 3; k++) {
        float x0 = pmod(k * 460.f + 120.f - off * 0.08f, SW + 700.f) - 350.f;
        float w = 50.f + k * 22.f;
        for (int y = 0; y < ymax; y++) {
            float cx = x0 + y * 0.42f, hw = w * (0.6f + y / (float)SH);
            float fade = (1.f - y / (float)ymax) * al;
            int xa = std::max(0, (int)(cx - hw)), xb = std::min(SW - 1, (int)(cx + hw));
            for (int x = xa; x <= xb; x++) { float t = 1.f - fabsf(x - cx) / hw; ADD(x, y, col, fade * t * t); }
        }
    }
}
static void cityLayer(float off, float step, float wmin, float wvar, float hmin, float hvar, uint32_t col, int seed, int detail) {
    int first = (int)floorf(off / step) - 2, count = (int)(SW / step) + 5;
    for (int k = 0; k < count; k++) {
        int i = first + k;
        float w = wmin + hf(i, seed) * wvar, h = hmin + hf(i, seed + 1) * hvar;
        int x = (int)(i * step - off + hf(i, seed + 2) * std::max(0.f, step - w * 0.6f)), top = (int)(SH - h);
        FR(x, top, (int)w, SH - top, col);
        if (hf(i, seed + 4) > 0.6f) FR(x + (int)(w * 0.3f), top - 18, (int)(w * 0.18f), 18, col);
        if (hf(i, seed + 7) > 0.7f) caps(x + w * 0.7f, (float)top, x + w * 0.7f, top - 46.f, 1.2f, 0.8f, col);
        if (detail == 1) {
            for (int wy = top + 12; wy < SH - 10; wy += 18)
                for (int wx = x + 7; wx < x + (int)w - 10; wx += 13)
                    if (hf(i * 131 + wx - x, wy) > 0.74f) {
                        uint32_t wc = hf(i * 131 + wx - x, wy + 1) > 0.5f ? 0xffc46b : 0x6be8ff;
                        float fl = hf(i * 131 + wx - x + 1, wy) > 0.96f ? 0.5f + 0.5f * sinf(gtime * 8 + wx) : 1.f;
                        FR(wx, wy, 5, 8, wc, 0.42f * fl);
                    }
        } else if (detail == 2) {
            uint32_t neon = hf(i, seed + 5) > 0.5f ? 0xff4fb0 : 0x3cf0ff;
            float pulse = 0.75f + 0.25f * sinf(gtime * 2.3f + i);
            for (int k2 = 0; k2 < (int)w; k2++) { ADD(x + k2, top, neon, 0.7f * pulse); ADD(x + k2, top + 1, neon, 0.25f * pulse); }
            if (hf(i, seed + 6) > 0.45f) {
                float sx = x + w * 0.25f, sy = top + 40.f;
                glow(sx + 11, sy + 45, 70, neon, 0.16f * pulse);
                rrectStroke(sx, sy, 22, 90, 7, 2.5f, neon, 0.9f * pulse);
                for (int q = 0; q < 4; q++) rrect(sx + 7, sy + 13 + q * 18, 8, 9, 2, neon, 0.55f * pulse);
            }
        }
    }
}
static void drawSnow(const Theme& T) {
    (void)T;
    for (int i = 0; i < 90; i++) {
        const Amb& a = amb[i];
        float r = 1.2f + 1.6f * a.s;
        if (a.s > 1.15f) glow(a.x, a.y, r * 3.f, 0xeaf2ff, 0.18f);
        circ(a.x, a.y, r, 0xf2f6ff, 0.55f + 0.3f * (a.s - 0.6f));
    }
}
static void drawBackground(int th, float cam) {
    const Theme& T = THc[th];
    skyFill(T);
    float o = cam * SC;
    if (th == 0) {
        float mx = 980 - o * 0.03f;
        glow(mx, 150, 440, 0x8fbcb4, 0.20f);
        glow(mx, 150, 150, 0xdfeee6, 0.25f);
        circ(mx, 150, 56, 0xe6efe4, 0.92f);
        circ(mx - 16, 138, 11, 0xcfdcd2, 0.55f); circ(mx + 18, 166, 7, 0xcfdcd2, 0.5f); circ(mx + 8, 128, 5, 0xcfdcd2, 0.4f);
        ridge(o * 0.05f, 440, 34, 0.004f, 18, 0.011f, lerpc(T.far_, T.fog, 0.45f));
        fogBand(330, SH, T.fog, 0.0f, 0.55f);
        bambooLayer(cam, 0.16f, 70.f, 7.f, lerpc(T.far_, T.fog, 0.15f), lerpc(T.far_, T.fog, 0.35f), -20, 120, 11, 12.f);
        fogBand(240, SH, T.fog, 0.0f, 0.45f);
        bambooLayer(cam, 0.34f, 120.f, 12.f, T.mid, lerpc(T.mid, T.fog, 0.2f), -40, 140, 23, 20.f);
        lightShafts(o, 0xbfe6da, 0.07f);
        fogBand(420, SH, T.fog, 0.0f, 0.3f);
        bambooLayer(cam, 0.58f, 210.f, 20.f, T.near_, lerpc(T.near_, T.fog, 0.12f), -60, 120, 37, 30.f);
        fogBand(0, SH, T.fog, 0.10f, 0.16f);
        if (xmas) drawSnow(T);
        else for (int i = 0; i < 40; i++) { const Amb& a = amb[i]; ellip(a.x, a.y, 5.f * a.s, 1.7f * a.s, gtime * 1.7f + a.p, 0x5f9483, 0.75f); }
        for (int i = 0; i < 22; i++) {
            float fx = pmod(hf(i, 1) * (SW + 200) - o * 0.4f + sinf(gtime * 0.5f + i) * 30.f, SW + 200.f) - 100.f;
            float fy = 180 + hf(i, 2) * 430 + sinf(gtime * 0.8f + i * 2.f) * 22.f;
            float fl = 0.5f + 0.5f * sinf(gtime * 3.f + i * 1.7f);
            glow(fx, fy, 14, 0xffe7a0, 0.45f * fl);
            circ(fx, fy, 1.6f, 0xfff6d0, 0.9f * fl);
        }
    } else {
        glow(300 - o * 0.04f, 280, 460, 0xff3fa4, 0.10f);
        glow(1020 - o * 0.04f, 200, 420, 0x3cf0ff, 0.08f);
        if (lightningT > 0) { float a = lightningT / 0.35f; fogBand(0, SH, 0xd8d0ff, 0.45f * a, 0.12f * a); }
        cityLayer(o * 0.10f, 70.f, 40.f, 60.f, 200.f, 260.f, lerpc(T.far_, T.fog, 0.3f), 5, 0);
        fogBand(300, SH, T.fog, 0.0f, 0.5f);
        cityLayer(o * 0.28f, 110.f, 60.f, 50.f, 160.f, 260.f, T.mid, 17, 1);
        fogBand(420, SH, T.fog, 0.0f, 0.35f);
        cityLayer(o * 0.52f, 190.f, 80.f, 70.f, 120.f, 220.f, T.near_, 29, 2);
        fogBand(560, SH, T.fog, 0.0f, 0.25f);
        fogBand(0, SH, T.fog, 0.06f, 0.12f);
        if (xmas) drawSnow(T);
        else for (int i = 0; i < 90; i++) { const Amb& a = amb[i]; caps(a.x, a.y, a.x - 4.f * a.s, a.y - 24.f * a.s, 0.6f, 0.6f, 0x9a8fd6, 0.30f); }
    }
}
static void drawForeground(int th, float cam) {
    if (th != 0) return;
    float off = cam * SC * 1.3f, step = 150.f;
    int first = (int)floorf(off / step) - 1;
    for (int k = 0; k < (int)(SW / step) + 3; k++) {
        int i = first + k;
        if (hf(i, 77) < 0.35f) continue;
        float bx = i * step - off + hf(i, 78) * 60.f;
        int n = 5 + (int)(hf(i, 79) * 6);
        for (int j = 0; j < n; j++) {
            float x = bx + j * 7.f, h = 16.f + hf(i * 17 + j, 80) * 30.f;
            float sw = sinf(gtime * 1.3f + i + j * 0.6f) * 5.f;
            caps(x, SH + 4.f, x + sw + (j - n / 2) * 2.f, SH - h, 3.5f, 0.6f, 0x030509);
        }
    }
}

// ---------------------------------------------------------------------
//  Terreno y obstaculos
// ---------------------------------------------------------------------
static bool terr(int c, int r) {
    if (c < 0 || c >= LWc || r < 0 || r >= LH) return true;
    char ch = grid[r][c];
    return ch == '#' || ch == 'L' || ch == 'T';
}
static void drawTerrainTile(int c, int r, int th) {
    const Theme& T = THc[th];
    int x = (int)floorf(wsx(c * (float)TS)), y = (int)floorf(wsy(r * (float)TS));
    bool up = !terr(c, r - 1), dn = !terr(c, r + 1), lf = !terr(c - 1, r), rt = !terr(c + 1, r);
    int wx0 = c * 32, wy0 = r * 32;
    const uint32_t* pal = rockPal[th];
    if (!up && !dn && !lf && !rt) {
        int x0 = x, y0 = y, x1 = x + 31, y1 = y + 31;
        if (!clipBox(x0, y0, x1, y1)) return;
        for (int yy = y0; yy <= y1; yy++) {
            uint32_t* row = FB + (size_t)yy * SW;
            for (int xx = x0; xx <= x1; xx++) row[xx] = pal[noiseAt(wx0 + xx - x, wy0 + yy - y)];
        }
        return;
    }
    const float R = 10.f;
    bool tl = up && lf, tr = up && rt, bl = dn && lf, br = dn && rt;
    float rimA = th == 0 ? 0.5f : 0.35f;
    for (int py = 0; py < 32; py++) for (int px = 0; px < 32; px++) {
        int X = x + px, Y = y + py;
        if ((unsigned)X >= (unsigned)SW || (unsigned)Y >= (unsigned)SH) continue;
        float fx = px + 0.5f, fy = py + 0.5f, de = 99.f, cv = 1.f;
        if (up) de = std::min(de, fy);
        if (dn) de = std::min(de, 32 - fy);
        if (lf) de = std::min(de, fx);
        if (rt) de = std::min(de, 32 - fx);
        float cxr = -1, cyr = -1;
        if (tl && fx < R && fy < R) { cxr = R; cyr = R; }
        else if (tr && fx > 32 - R && fy < R) { cxr = 32 - R; cyr = R; }
        else if (bl && fx < R && fy > 32 - R) { cxr = R; cyr = 32 - R; }
        else if (br && fx > 32 - R && fy > 32 - R) { cxr = 32 - R; cyr = 32 - R; }
        if (cxr >= 0) {
            float d = sqrtf((fx - cxr) * (fx - cxr) + (fy - cyr) * (fy - cyr)) - R;
            cv = cov(d); de = std::min(de, -d);
            if (cv <= 0) continue;
        }
        uint32_t col = pal[noiseAt(wx0 + px, wy0 + py)];
        float rim = clampf(1.f - (de - 2.f) / 8.f, 0, 1);
        col = lerpc(col, T.rim, rim * rim * rimA * ((up && fy < 10) ? 1.f : 0.6f));
        if (de < 2.4f) col = lerpc(col, T.ink, clampf(2.4f - de, 0, 1));
        BL(X, Y, col, cv);
    }
}
// musgo, hierba y flores sobre un borde superior (x,y en pantalla; c,r para variar)
static void decorTop(float x, float y, int c, int r, int th, bool roundL, bool roundR) {
    const Theme& T = THc[th];
    int p0 = roundL ? 5 : 0, p1 = roundR ? 27 : 32;
    if (th == 0) {
        for (int px = p0; px < p1; px++) {
            float t = 3.f + 4.f * noiseAt(c * 32 + px, r * 9) / 255.f;
            int X = (int)x + px;
            for (int k = 0; k < (int)ceilf(t) + 1; k++) BL(X, (int)y + k - 1, T.moss, clampf(t - k, 0, 1) * 0.95f);
            BL(X, (int)y - 1, T.grass, 0.55f);
        }
        for (int k = 0; k < 4; k++) {
            float h = hf(c * 4 + k, r);
            if (h < 0.4f) continue;
            float bx = x + 3 + k * 8 + hf(k, c) * 5, len = 5 + h * 13, sw = sinf(gtime * 1.6f + c * 0.7f + k) * 2.5f;
            caps(bx, y + 1, bx + sw + 2, y + 1 - len, 1.7f, 0.3f, (k & 1) ? T.grass : T.moss);
        }
        if (hf(c, r + 50) > 0.92f) {
            float fx = x + 8 + hf(c, r + 51) * 16;
            caps(fx, y, fx + 1, y - 9, 0.7f, 0.5f, T.moss);
            for (int p = 0; p < 5; p++) { float a = p * 2 * PI / 5 + gtime * 0.3f; circ(fx + 1 + cosf(a) * 2.4f, y - 10 + sinf(a) * 2.4f, 1.6f, 0xf4efd8); }
            circ(fx + 1, y - 10, 1.2f, T.accent);
            glow(fx + 1, y - 10, 14, T.accent, 0.25f);
        }
    } else {
        FR((int)x + p0, (int)y, p1 - p0, 2, T.rim, 0.9f);
        for (int k = 1; k <= 6; k++) for (int px = p0; px < p1; px++) ADD((int)x + px, (int)y - k, T.rim, 0.14f * (1 - k / 7.f));
    }
    if (xmas) {   // capa de nieve
        for (int px = p0; px < p1; px++) {
            float e = std::min(px - p0 + 0.5f, p1 - px - 0.5f);
            float t = 3.5f + 3.5f * noiseAt(c * 32 + px, r * 13 + 7) / 255.f;
            if (e < 4.f && (roundL || roundR)) t *= 0.4f + 0.15f * e;
            int X = (int)x + px;
            float top = y + 1 - t;
            int y0 = (int)floorf(top);
            BL(X, y0, 0xf4f8ff, 1.f - (top - y0));
            for (int yy = y0 + 1; yy <= (int)y + 1; yy++) BL(X, yy, yy >= (int)y ? 0xb9cbe6 : 0xf4f8ff, 1.f);
            if (hf(c * 32 + px, r) > 0.985f) ADD(X, y0 + 1, 0xffffff, 0.9f);
        }
    }
}
static void drawTerrainDecor(int c, int r, int th) {
    const Theme& T = THc[th];
    float x = floorf(wsx(c * (float)TS)), y = floorf(wsy(r * (float)TS));
    bool up = r > 0 && !terr(c, r - 1) && grid[r - 1][c] != 'C';
    bool dn = r + 1 < LH && !terr(c, r + 1);
    if (up) decorTop(x, y, c, r, th, !terr(c - 1, r), !terr(c + 1, r));
    if (dn && th == 0 && hf(c, r + 11) > 0.55f) {
        float bx = x + 6 + hf(c, r + 12) * 20, len = 10 + hf(c, r + 13) * 26, sw = sinf(gtime * 0.9f + c) * 3.f;
        caps(bx, y + 31, bx + sw, y + 31 + len, 2.2f, 0.4f, 0x0a1218);
        ellip(bx + sw + 2, y + 31 + len * 0.7f, 3.5f, 1.4f, 0.6f, T.moss, 0.9f);
    }
    if (dn && th == 1) FR((int)x, (int)y + 31, 32, 1, T.rim, 0.25f);
    if (dn && xmas) {   // guirnalda de luces
        float y0 = y + 31;
        for (int k = 0; k < 16; k++) {
            float t0 = k / 16.f, t1 = (k + 1) / 16.f;
            caps(x + t0 * 32, y0 + sinf(t0 * PI) * 7.f, x + t1 * 32, y0 + sinf(t1 * PI) * 7.f, 0.7f, 0.7f, 0x0a0c10, 0.9f);
        }
        static const uint32_t LC[4] = { 0xff4a5a, 0xffd24a, 0x4aff9a, 0x5ab8ff };
        uint32_t lc = LC[(c + r) & 3];
        float on = 0.55f + 0.45f * sinf(gtime * 3.f + (c + r) * 1.3f);
        float bx = x + 16, by = y0 + 9.f;
        glow(bx, by, 18, lc, 0.35f * on);
        caps(bx, by - 3, bx, by - 1, 1.4f, 1.4f, 0x2a2e36);
        ellip(bx, by + 1.5f, 2.6f, 3.4f, 0, lerpc(0x20242c, lc, on));
        circ(bx - 0.8f, by + 0.4f, 0.9f, 0xffffff, 0.7f * on);
    }
}
static void thorn(float bx, float by, float dx, float dy, float h, float hw, uint32_t light, uint32_t dark, uint32_t ink) {
    static const float U[5] = { 0, .5f, 1, .45f, 0 }, V[5] = { -1, -.62f, .12f, .55f, 1 };
    float X[5], Y[5];
    auto mk = [&](float hh, float ww, float back) {
        for (int k = 0; k < 5; k++) {
            float u = U[k] * hh - (U[k] == 0 ? back : 0), v = V[k] * ww;
            X[k] = bx + dx * u - dy * v; Y[k] = by + dy * u + dx * v;
        }
    };
    mk(h + 3.f, hw + 2.f, 1.f); poly(X, Y, 5, ink);
    mk(h, hw, 0.f); poly(X, Y, 5, dark);
    float X2[4] = { X[0], X[1], X[2], bx }, Y2[4] = { Y[0], Y[1], Y[2], by };
    poly(X2, Y2, 4, light);
}
static void drawSpikeTile(int c, int r, char ch, int th) {
    const Theme& T = THc[th];
    float x = wsx(c * (float)TS), y = wsy(r * (float)TS);
    if (th == 1) glow(x + 16, y + 16, 28, T.spike, 0.22f);
    static const float hs[3] = { 14.f, 18.f, 14.f };
    for (int k = 0; k < 3; k++) {
        float o = 6.f + k * 10.f, h = hs[k] + hf(c * 3 + k, r) * 2.f;
        if (ch == '^') thorn(x + o, y + 32, 0, -1, h, 5.f, T.spike, T.spikeSh, T.ink);
        else if (ch == 'v') thorn(x + 32 - o, y, 0, 1, h, 5.f, T.spike, T.spikeSh, T.ink);
        else if (ch == '>') thorn(x, y + o, 1, 0, h, 5.f, T.spike, T.spikeSh, T.ink);
        else thorn(x + 32, y + 32 - o, -1, 0, h, 5.f, T.spike, T.spikeSh, T.ink);
    }
}
static void drawCrumble(int c, int r, int th) {
    const Theme& T = THc[th];
    float x = wsx(c * (float)TS), y = wsy(r * (float)TS);
    int s = crumbleS[r][c];
    if (s == 2) { rrectStroke(x + 2, y + 2, 28, 28, 7, 1.5f, T.crumble, 0.3f); return; }
    if (s == 1) { x += (frand() - 0.5f) * 3.f; y += (frand() - 0.5f) * 3.f; }
    rrect(x, y, 32, 32, 9, T.ink);
    rrect(x + 2, y + 2, 28, 28, 7, T.crumble);
    rrect(x + 4, y + 3, 24, 8, 4, lerpc(T.crumble, 0xffffff, 0.22f), 0.7f);
    rrect(x + 4, y + 21, 24, 8, 4, lerpc(T.crumble, 0x000000, 0.35f), 0.6f);
    uint32_t cr = lerpc(T.crumble, T.ink, 0.7f);
    caps(x + 7, y + 6, x + 14, y + 16, 0.9f, 0.6f, cr); caps(x + 14, y + 16, x + 10, y + 26, 0.6f, 0.4f, cr);
    caps(x + 23, y + 7, x + 19, y + 17, 0.8f, 0.6f, cr); caps(x + 19, y + 17, x + 26, y + 24, 0.6f, 0.4f, cr);
}
static void drawSpring(int c, int r, int th) {
    float x = wsx(c * (float)TS), y = wsy(r * (float)TS);
    float comp = springT[r][c] > 0 ? springT[r][c] / 0.3f : 0.f;
    float top = y + 14 - comp * 8;
    rrect(x + 2, y + 25, 28, 7, 3, THc[th].ink);
    rrect(x + 4, y + 26, 24, 5, 2, 0x55506a);
    float ya0 = top + 5, ya1 = y + 26;
    for (int k = 0; k < 4; k++) {
        float yA = ya0 + (ya1 - ya0) * k / 4.f, yB = ya0 + (ya1 - ya0) * (k + 1) / 4.f;
        caps((k & 1) ? x + 9 : x + 23, yA, (k & 1) ? x + 23 : x + 9, yB, 1.7f, 1.7f, 0xc9c4dc);
    }
    rrect(x + 1, top - 1, 30, 8, 4, THc[th].ink);
    rrect(x + 2, top, 28, 6, 3, 0xf2c14e);
    FR((int)x + 6, (int)top + 1, 20, 1, 0xfff0a8, 0.8f);
    if (comp > 0) glow(x + 16, top, 30, 0xffd84a, 0.4f * comp);
}
static void drawEmitter(const Laser& l, int th) {
    float x = wsx(l.c * (float)TS), y = wsy(l.r * (float)TS);
    if (x < -40 || x > SW + 40) return;
    int st = laserState(l, levelTime);
    rrect(x + 4, y + 10, 24, 22, 7, THc[th].ink);
    rrect(x + 6, y + 12, 20, 18, 6, 0x2e2b44);
    rrect(x + 8, y + 13, 16, 5, 2.5f, 0x4f4a6c, 0.8f);
    circ(x + 16, y + 26, 5.f, 0x1a0b14);
    circ(x + 16, y + 26, 3.6f, 0xff3b6e, st == 2 ? 1.f : (st == 1 ? 0.6f + 0.4f * sinf(gtime * 40) : 0.45f));
    glow(x + 16, y + 28, st == 2 ? 32.f : 16.f, 0xff3b6e, st == 2 ? 0.6f : 0.25f);
}
static void drawLasers() {
    for (const Laser& l : lasers) {
        int st = laserState(l, levelTime);
        if (st == 0) continue;
        float x = wsx(l.c * TS + 8.f);
        if (x < -20 || x > SW + 20) continue;
        int top = (int)wsy((l.r + 1) * (float)TS) - 2, bot = (int)wsy(laserBottom(l) * (float)TS);
        int X = (int)floorf(x);
        if (st == 1) {
            for (int y = top; y < bot; y++) if (fmodf(y + gtime * 300.f, 14.f) < 7.f) { BL(X, y, 0xff6f9a, 0.6f); BL(X - 1, y, 0xff6f9a, 0.25f); }
            continue;
        }
        for (int y = std::max(0, top); y < std::min(SH, bot); y++) {
            float fl = 0.85f + 0.15f * sinf(gtime * 50.f + y * 0.15f);
            for (int dx = -13; dx <= 13; dx++) {
                float d = fabsf((float)dx);
                if (d <= 1.5f) BL(X + dx, y, 0xfff0f4, 1.f);
                else { float t = 1.f - d / 14.f; ADD(X + dx, y, 0xff3b6e, fl * 0.85f * t * t); }
            }
        }
        glow(x, (float)bot, 26, 0xff3b6e, 0.7f);
        glow(x, (float)bot, 8, 0xffffff, 0.6f);
    }
}
static void drawSaw(float cx, float cy, float ang, int th) {
    if (cx < -40 || cx > SW + 40 || cy < -40 || cy > SH + 40) return;
    const Theme& T = THc[th];
    if (th == 1) glow(cx, cy, 54, 0xff4fb0, 0.22f);
    circ(cx, cy, 28.f, T.saw, 0.08f);
    float X[24], Y[24];
    auto teeth = [&](float rb, float rt) {
        for (int k = 0; k < 12; k++) {
            float a = ang + k * 2 * PI / 12;
            X[2 * k] = cx + cosf(a) * rb; Y[2 * k] = cy + sinf(a) * rb;
            X[2 * k + 1] = cx + cosf(a + 0.32f) * rt; Y[2 * k + 1] = cy + sinf(a + 0.32f) * rt;
        }
    };
    teeth(20.5f, 28.5f); poly(X, Y, 24, T.ink);
    teeth(18.5f, 25.5f); poly(X, Y, 24, T.saw);
    circ(cx, cy, 15.5f, T.sawDark);
    circ(cx, cy, 13.f, lerpc(T.sawDark, T.saw, 0.25f));
    for (int k = 0; k < 3; k++) { float a = -ang * 0.6f + k * 2 * PI / 3; circ(cx + cosf(a) * 8.f, cy + sinf(a) * 8.f, 2.4f, T.sawDark); }
    circ(cx, cy, 5.f, T.ink); circ(cx - 1.2f, cy - 1.2f, 2.f, T.saw, 0.8f);
    ellip(cx - 7, cy - 9, 6, 2.2f, -0.6f, 0xffffff, 0.35f);
}
static void drawSawPaths(int th) {
    uint32_t c = th ? 0x7a6ac0 : 0x9cc8bf;
    for (const Saw& s : saws) {
        if (s.type == SAW_H) { for (float x = s.a; x <= s.b; x += 7) circ(wsx(x), wsy(s.y0), 1.3f, c, 0.35f); }
        else if (s.type == SAW_V) { for (float y = s.a; y <= s.b; y += 7) circ(wsx(s.x0), wsy(y), 1.3f, c, 0.35f); }
        else if (s.type == SAW_ORBIT) {
            int n = (int)(s.R * 0.9f);
            for (int k = 0; k < n; k++) { float a = k * 2 * PI / n; circ(wsx(s.x0 + cosf(a) * s.R), wsy(s.y0 + sinf(a) * s.R), 1.3f, c, 0.35f); }
            circ(wsx(s.x0), wsy(s.y0), 3.f, c, 0.5f);
        }
    }
}

// ---------------------------------------------------------------------
//  Akari y Kuro (formas suaves en coordenadas locales; pies en 0,0)
// ---------------------------------------------------------------------
static float gFX, gFY, gSX = 1, gSY = 1, gLean = 0; static int gFace = 1;
static void LT(float lx, float ly, float& X, float& Y) { lx -= ly * gLean; X = gFX + gFace * lx * SC * gSX; Y = gFY + ly * SC * gSY; }
static float LS(float r) { return r * SC * (gSX + gSY) * 0.5f; }
static void lCirc(float x, float y, float r, uint32_t c, float a = 1) { float X, Y; LT(x, y, X, Y); circ(X, Y, LS(r), c, a); }
static void lCaps(float ax, float ay, float bx, float by, float ra, float rb, uint32_t c, float a = 1) {
    float X0, Y0, X1, Y1; LT(ax, ay, X0, Y0); LT(bx, by, X1, Y1); caps(X0, Y0, X1, Y1, LS(ra), LS(rb), c, a);
}
static void lEll(float x, float y, float rx, float ry, float rot, uint32_t c, float a = 1) {
    float X, Y; LT(x, y, X, Y); ellip(X, Y, rx * SC * gSX, ry * SC * gSY, rot * gFace, c, a);
}
static void lPoly(const float* P, int n, uint32_t c, float a = 1) {
    float X[32], Y[32];
    for (int i = 0; i < n; i++) LT(P[2 * i], P[2 * i + 1], X[i], Y[i]);
    poly(X, Y, n, c, a);
}

static const uint32_t C_HAIR = 0xff6fae, C_HAIR_D = 0xc9417f, C_HAIR_L = 0xffc8e2, C_SKIN = 0xffe6d6, C_SKIN_D = 0xf2b9a2,
    C_EYE = 0x39c6ff, C_EYE_D = 0x1d4f9e, C_LASH = 0x1b1230, C_NAVY = 0x2a3576, C_NAVY_D = 0x1b2154, C_WHITE = 0xf7f5ff,
    C_LAV = 0xc6c2e6, C_RED = 0xff4257, C_RED_D = 0xb0213c, C_LEG = 0x262a52, C_LEG_D = 0x191c3a, C_SHOE = 0x15101f,
    C_BLUSH = 0xff8fa8, C_INK = 0x0b0814;

static void drawChainS(const Chain& ch, float r0, float r1, uint32_t c, uint32_t hl) {
    for (int i = 0; i < ch.n - 1; i++) {
        float ra = (r0 + (r1 - r0) * i / (ch.n - 1)) * SC, rb = (r0 + (r1 - r0) * (i + 1) / (ch.n - 1)) * SC;
        caps(wsx(ch.x[i]), wsy(ch.y[i]), wsx(ch.x[i + 1]), wsy(ch.y[i + 1]), ra, rb, c);
    }
    for (int i = 0; i < ch.n - 2; i++)
        caps(wsx(ch.x[i]) - 1.5f, wsy(ch.y[i]), wsx(ch.x[i + 1]) - 1.5f, wsy(ch.y[i + 1]), 1.0f, 0.6f, hl, 0.5f);
}

static void drawEye(float ex, float ey, float sc, bool blink) {
    if (blink) { lCaps(ex - 1.1f * sc, ey + 0.2f, ex + 1.1f * sc, ey + 0.2f, 0.3f, 0.3f, C_LASH); return; }
    lEll(ex, ey, 1.08f * sc, 1.6f, 0, C_EYE_D);
    lEll(ex, ey + 0.45f, 0.88f * sc, 1.05f, 0, C_EYE);
    lEll(ex, ey + 0.1f, 0.42f * sc, 0.72f, 0, 0x0d1838);
    lCirc(ex - 0.35f * sc, ey - 0.62f, 0.42f, 0xffffff);
    lCirc(ex + 0.35f * sc, ey + 0.8f, 0.2f, 0xffffff, 0.85f);
    lCaps(ex - 1.25f * sc, ey - 1.55f, ex + 1.15f * sc, ey - 1.8f, 0.4f, 0.32f, C_LASH);
    lCaps(ex + 1.15f * sc, ey - 1.8f, ex + 1.65f * sc, ey - 2.2f, 0.26f, 0.1f, C_LASH);
}

// pose: 0 quieta, 1 corriendo, 2 subiendo, 3 cayendo, 4 deslizando en pared
static void drawAkari(float fx, float fy, int face, float sx, float sy, int pose, float anim) {
    canvasBegin((int)fx - 95, (int)fy - 125, 190, 160);
    gFX = fx; gFY = fy; gFace = face; gSX = sx; gSY = sy;
    gLean = pose == 1 ? 0.10f : (pose == 2 ? -0.04f : 0.f);
    float s = sinf(anim), c = cosf(anim);
    float bob = pose == 0 ? sinf(gtime * 2.2f) * 0.25f : (pose == 1 ? -fabsf(c) * 0.5f : 0.f);

    drawChainS(tailB, 2.7f, 0.7f, C_HAIR_D, C_HAIR);
    // bufanda
    for (int i = 0; i < scarf.n - 1; i++) {
        float ra = (1.5f - 0.5f * i / (scarf.n - 1)) * SC, rb = (1.5f - 0.5f * (i + 1) / (scarf.n - 1)) * SC;
        caps(wsx(scarf.x[i]), wsy(scarf.y[i]), wsx(scarf.x[i + 1]), wsy(scarf.y[i + 1]), ra, rb, i > scarf.n / 2 ? C_RED_D : C_RED);
    }
    // piernas
    float hipY = -6.2f + bob;
    float f1x, f1y, f2x, f2y, k1x, k1y, k2x, k2y;
    float h1x = -1.2f, h2x = 1.2f;
    switch (pose) {
        case 1: {
            f1x = -0.4f + 3.0f * s; f1y = -0.9f - 1.8f * std::max(0.f, -c);
            f2x = 0.4f - 3.0f * s;  f2y = -0.9f - 1.8f * std::max(0.f, c);
            k1x = (h1x + f1x) * 0.5f + 1.0f; k1y = (hipY + f1y) * 0.5f;
            k2x = (h2x + f2x) * 0.5f + 1.0f; k2y = (hipY + f2y) * 0.5f;
        } break;
        case 2: f1x = -2.2f; f1y = -2.8f; k1x = -0.2f; k1y = -4.4f; f2x = 1.8f; f2y = -1.6f; k2x = 2.6f; k2y = -4.0f; break;
        case 3: f1x = -2.8f; f1y = -0.6f; k1x = -2.0f; k1y = -3.6f; f2x = 2.6f; f2y = -1.2f; k2x = 2.2f; k2y = -3.8f; break;
        case 4: f1x = -1.0f; f1y = -0.8f; k1x = -0.6f; k1y = -3.6f; f2x = 2.4f; f2y = -2.8f; k2x = 2.8f; k2y = -4.8f; break;
        default: f1x = -1.4f; f1y = -0.9f; k1x = -1.3f; k1y = -3.5f; f2x = 1.6f; f2y = -0.9f; k2x = 1.4f; k2y = -3.5f; break;
    }
    lCaps(h1x, hipY, k1x, k1y, 1.15f, 1.05f, C_LEG_D); lCaps(k1x, k1y, f1x, f1y, 1.05f, 0.9f, C_LEG_D);
    lEll(f1x + 0.5f, f1y - 0.2f, 1.45f, 0.85f, 0, C_SHOE);
    lCaps(h2x, hipY, k2x, k2y, 1.15f, 1.05f, C_LEG); lCaps(k2x, k2y, f2x, f2y, 1.05f, 0.9f, C_LEG);
    lEll(f2x + 0.5f, f2y - 0.2f, 1.45f, 0.85f, 0, C_SHOE);
    lEll(f2x + 0.9f, f2y - 0.6f, 0.6f, 0.25f, 0, 0x5a5078, 0.8f);
    // brazos (traseros)
    float sh1x = -2.4f, sh2x = 2.0f, shY = -11.4f + bob, a1x, a1y, a2x, a2y;
    switch (pose) {
        case 1: a1x = -2.4f - 2.6f * s; a1y = -8.4f + bob; a2x = 2.0f + 2.6f * s; a2y = -8.4f + bob; break;
        case 2: a1x = -4.2f; a1y = -14.5f; a2x = 4.0f; a2y = -15.0f; break;
        case 3: a1x = -5.0f; a1y = -12.2f; a2x = 5.2f; a2y = -12.8f; break;
        case 4: a1x = -4.6f; a1y = -14.0f; a2x = 2.8f; a2y = -9.0f; break;
        default: a1x = -3.2f; a1y = -7.8f + bob; a2x = 2.8f; a2y = -7.8f + bob; break;
    }
    lCaps(sh1x, shY, a1x, a1y, 0.85f, 0.72f, C_SKIN_D); lCirc(a1x, a1y, 0.9f, C_SKIN_D);
    // falda
    float fl = pose == 1 ? s * 0.6f : (pose == 3 ? 1.2f : 0.f);
    float sk[] = { -3.4f, -8.6f + bob, 3.6f, -8.6f + bob, 5.4f + fl * 0.3f, -4.4f + bob, 0.2f, -3.9f + bob, -5.2f - fl * 0.3f, -4.4f + bob };
    lPoly(sk, 5, C_NAVY);
    lCaps(-1.0f, -8.2f + bob, -1.9f, -4.4f + bob, 0.18f, 0.18f, C_NAVY_D);
    lCaps(1.6f, -8.2f + bob, 2.5f, -4.4f + bob, 0.18f, 0.18f, C_NAVY_D);
    // torso
    float tb[] = { -3.0f, -12.2f + bob, 3.0f, -12.2f + bob, 3.5f, -8.2f + bob, -3.5f, -8.2f + bob };
    lPoly(tb, 4, C_WHITE);
    float tbs[] = { -3.0f, -12.2f + bob, -1.4f, -12.2f + bob, -1.8f, -8.2f + bob, -3.5f, -8.2f + bob };
    lPoly(tbs, 4, C_LAV, 0.7f);
    float colr[] = { -3.3f, -12.5f + bob, 1.4f, -12.5f + bob, -0.4f, -9.7f + bob, -3.7f, -10.7f + bob };
    lPoly(colr, 4, C_NAVY);
    lCaps(-3.1f, -11.0f + bob, -0.5f, -10.1f + bob, 0.18f, 0.18f, C_WHITE);
    lEll(1.5f, -10.6f + bob, 1.15f, 0.7f, 0.5f, C_RED); lEll(3.0f, -10.6f + bob, 1.15f, 0.7f, -0.5f, C_RED);
    lCirc(2.25f, -10.6f + bob, 0.55f, C_RED_D);
    lCaps(2.1f, -10.3f + bob, 1.7f, -8.7f + bob, 0.35f, 0.2f, C_RED);
    lCaps(-1.8f, -12.0f + bob, 2.6f, -12.0f + bob, 0.95f, 0.95f, C_RED);   // bufanda al cuello
    // pelo de atras
    lCirc(-0.6f, -17.4f + bob, 6.9f, C_HAIR_D);
    lEll(-2.0f, -13.4f + bob, 3.4f, 3.2f, 0.3f, C_HAIR_D);
    // cara
    lEll(1.1f, -15.4f + bob, 5.0f, 5.1f, 0, C_SKIN);
    lEll(2.0f, -12.0f + bob, 2.3f, 1.4f, 0.4f, C_SKIN);
    // flequillo
    float b = bob;
    float bang[] = { -6.9f, -16.8f + b, -6.4f, -21.0f + b, -3.2f, -24.0f + b, 1.0f, -24.6f + b, 4.8f, -22.6f + b, 6.8f, -19.4f + b,
                     6.9f, -16.4f + b, 6.1f, -14.2f + b, 5.3f, -17.6f + b, 4.0f, -16.3f + b, 2.8f, -18.1f + b, 1.3f, -16.0f + b,
                     -0.1f, -18.2f + b, -1.4f, -16.6f + b, -2.7f, -17.6f + b, -4.4f, -12.4f + b, -6.4f, -14.6f + b };
    lPoly(bang, 17, C_HAIR);
    lCaps(-3.8f, -21.6f + b, -1.0f, -23.3f + b, 0.38f, 0.38f, C_HAIR_L, 0.8f);
    lCaps(-1.0f, -23.3f + b, 2.4f, -23.2f + b, 0.38f, 0.22f, C_HAIR_L, 0.8f);
    lCaps(-5.4f, -18.0f + b, -4.6f, -14.6f + b, 0.3f, 0.15f, C_HAIR_D, 0.8f);
    // ojos, rubor, boca
    bool blink = fmodf(gtime + 0.7f, 3.4f) < 0.12f;
    drawEye(0.6f, -15.0f + b, 0.82f, blink);
    drawEye(3.9f, -15.0f + b, 1.0f, blink);
    lEll(-0.2f, -13.3f + b, 1.0f, 0.42f, 0, C_BLUSH, 0.5f);
    lEll(4.9f, -13.3f + b, 0.8f, 0.4f, 0, C_BLUSH, 0.5f);
    if (pose == 2 || pose == 4) lEll(2.7f, -12.2f + b, 0.45f, 0.55f, 0, 0x8a2a3a);
    else lCaps(2.3f, -12.3f + b, 3.1f, -12.2f + b, 0.22f, 0.2f, 0x8a2a3a);
    if (xmas) {   // gorro de Papa Noel
        float sw = sinf(gtime * 3.f) * 0.4f - (pose == 1 ? 0.6f : 0.f);
        float hat[] = { -6.4f, -22.4f + b, 6.2f, -22.6f + b, 4.2f, -26.2f + b, -1.0f, -28.6f + b, -6.2f + sw, -28.4f + b, -8.6f + sw, -26.0f + b };
        lPoly(hat, 6, 0xd8283c);
        float sh[] = { 1.5f, -22.5f + b, 6.2f, -22.6f + b, 4.2f, -26.2f + b, 0.6f, -27.8f + b };
        lPoly(sh, 4, 0xa8182c, 0.8f);
        lCaps(-2.0f, -27.6f + b, -6.0f + sw, -27.8f + b, 0.35f, 0.25f, 0xff6a7a, 0.7f);
        lCaps(-6.9f, -22.0f + b, 6.8f, -22.2f + b, 1.25f, 1.25f, 0xf6f4f0);
        lCaps(-6.4f, -21.4f + b, 6.2f, -21.6f + b, 0.35f, 0.35f, 0xd8dce6, 0.8f);
        lCirc(-8.9f + sw, -25.6f + b, 1.5f, 0xf6f4f0);
        lCirc(-9.3f + sw, -26.1f + b, 0.6f, 0xffffff);
    } else {
        // horquilla
        lCirc(-3.7f, -21.4f + b, 0.85f, 0xffd84a);
        for (int k = 0; k < 4; k++) { float a = k * PI / 2 + 0.4f; lCaps(-3.7f, -21.4f + b, -3.7f + cosf(a) * 1.5f, -21.4f + b + sinf(a) * 1.5f, 0.35f, 0.1f, 0xffd84a); }
    }
    // coleta delantera y lazos
    drawChainS(tailA, 3.0f, 0.8f, C_HAIR, C_HAIR_L);
    circ(wsx(tailA.x[0]), wsy(tailA.y[0]), 1.5f * SC, C_RED);
    circ(wsx(tailB.x[0]), wsy(tailB.y[0]), 1.3f * SC, C_RED_D);
    // brazo delantero
    lCirc(sh2x, shY, 1.2f, C_WHITE);
    lCaps(sh2x, shY, a2x, a2y, 0.85f, 0.72f, C_SKIN); lCirc(a2x, a2y, 0.9f, C_SKIN);
    canvasEnd(C_INK, 1.f);
    gLean = 0;
}

static void drawXmasTree(float x, float y, float s) {
    if (x < -120 || x > SW + 120) return;
    glow(x, y - 50 * s, 90 * s, 0xffd98a, 0.16f);
    FR((int)(x - 4 * s), (int)(y - 14 * s), (int)(8 * s), (int)(14 * s), 0x3a2418);
    for (int k = 0; k < 4; k++) {
        float base = y - 10 * s - k * 20 * s, w = (34 - k * 7) * s, h = 30 * s;
        float Xo[3] = { x - w - 2, x + w + 2, x }, Yo[3] = { base + 2, base + 2, base - h - 3 };
        poly(Xo, Yo, 3, 0x061008);
        float X[3] = { x - w, x + w, x }, Y[3] = { base, base, base - h };
        poly(X, Y, 3, k & 1 ? 0x1f5a34 : 0x24683c);
        float Xs[3] = { x, x + w, x }, Ys[3] = { base, base, base - h };
        poly(Xs, Ys, 3, 0x123d22, 0.7f);
        for (int px = 0; px < (int)(w * 2); px += 2) {   // nieve en el borde de cada piso
            float wy = base - 1 + sinf(px * 0.5f + k) * 1.2f;
            circ(x - w + px, wy, 1.6f, 0xf0f6ff, 0.9f);
        }
    }
    static const uint32_t BC[4] = { 0xff4a5a, 0xffd24a, 0x5ab8ff, 0xff8fc4 };
    for (int i = 0; i < 12; i++) {
        float t = hf(i, 401), lvl = floorf(hf(i, 402) * 4);
        float base = y - 10 * s - lvl * 20 * s - 6 * s, w = (34 - lvl * 7) * s * 0.7f;
        float bx = x + (t * 2 - 1) * w * (1 - 0.15f), by = base - hf(i, 403) * 8 * s;
        float on = 0.6f + 0.4f * sinf(gtime * 2.5f + i * 1.9f);
        uint32_t c = BC[i & 3];
        glow(bx, by, 10 * s, c, 0.35f * on);
        circ(bx, by, 2.6f * s, c);
        circ(bx - 0.8f, by - 0.8f, 0.9f * s, 0xffffff, 0.8f);
    }
    float sy = y - 10 * s - 3 * 20 * s - 30 * s - 2;
    glow(x, sy, 40 * s, 0xffe08a, 0.5f + 0.15f * sinf(gtime * 3.f));
    float SX[10], SY[10];
    for (int k = 0; k < 10; k++) { float a = -PI / 2 + k * PI / 5, rr = (k & 1) ? 3.2f * s : 7.5f * s; SX[k] = x + cosf(a) * rr; SY[k] = sy + sinf(a) * rr; }
    poly(SX, SY, 10, 0xffd84a);
    // regalos
    rrect(x + 22 * s, y - 13 * s, 16 * s, 13 * s, 2, 0xd8283c); FR((int)(x + 29 * s), (int)(y - 13 * s), (int)(2 * s), (int)(13 * s), 0xffd84a);
    rrect(x - 40 * s, y - 10 * s, 14 * s, 10 * s, 2, 0x2f7fd8); FR((int)(x - 34 * s), (int)(y - 10 * s), (int)(2 * s), (int)(10 * s), 0xf6f4f0);
}
static void drawKuro(float sx, float sy, int th, bool happy) {
    if (sx < -80 || sx > SW + 80) return;

    glow(sx, sy - 18, 70, th ? 0x9a7cff : 0xffd890, 0.28f);
    canvasBegin((int)sx - 60, (int)sy - 80, 120, 90);
    gFX = sx; gFY = sy; gFace = -1; gSX = gSY = 1; gLean = 0;
    const uint32_t K = 0x17121f, K2 = 0x2a2238;
    float bob = sinf(gtime * 3.f) * 0.3f;
    float px = -3.5f, py = -1.5f;
    for (int i = 1; i <= 8; i++) {
        float t = i / 8.f, nx = -3.5f - t * 4.f - sinf(gtime * 2.5f + t * 3) * t * 1.6f, ny = -1.5f - t * 9.f;
        lCaps(px, py, nx, ny, 1.3f - (t - 0.125f) * 0.45f, 1.3f - t * 0.45f, K);
        px = nx; py = ny;
    }
    lEll(0, -4.4f, 4.8f, 4.4f, 0, K);
    lCaps(1.6f, -3, 1.8f, -0.5f, 0.95f, 0.9f, K); lCaps(3.4f, -3, 3.6f, -0.5f, 0.95f, 0.9f, K2);
    float hy = -11.f + bob;
    float e1[] = { -2.6f, hy - 1.5f, -2.4f, hy - 7.f, 0.8f, hy - 3.6f }, e2[] = { 2.8f, hy - 3.4f, 5.4f, hy - 6.8f, 5.2f, hy - 1.6f };
    lPoly(e1, 3, K); lPoly(e2, 3, K);
    float e3[] = { -1.9f, hy - 2.3f, -1.9f, hy - 5.6f, 0.0f, hy - 3.4f }; lPoly(e3, 3, 0xd46f9a, 0.6f);
    float e4[] = { 3.4f, hy - 3.4f, 4.9f, hy - 5.6f, 4.8f, hy - 2.2f }; lPoly(e4, 3, 0xd46f9a, 0.6f);
    lCirc(1.3f, hy, 4.7f, K);
    if (happy) {
        for (int e = 0; e < 2; e++) {
            float ex = e ? 3.1f : -0.1f;
            lCaps(ex - 0.9f, hy, ex, hy - 0.9f, 0.35f, 0.35f, 0xffd84a); lCaps(ex, hy - 0.9f, ex + 0.9f, hy, 0.35f, 0.35f, 0xffd84a);
        }
    } else {
        lEll(-0.1f, hy - 0.2f, 1.05f, 1.35f, 0, 0xffd84a); lEll(3.1f, hy - 0.2f, 0.95f, 1.3f, 0, 0xffd84a);
        lEll(-0.1f, hy - 0.2f, 0.3f, 1.0f, 0, 0x120c08); lEll(3.1f, hy - 0.2f, 0.28f, 0.95f, 0, 0x120c08);
        lCirc(-0.4f, hy - 0.8f, 0.3f, 0xffffff); lCirc(2.8f, hy - 0.8f, 0.28f, 0xffffff);
    }
    lCirc(1.5f, hy + 1.6f, 0.4f, 0xff8fb8);
    lCaps(-2.6f, -7.6f, 4.6f, -7.6f, 0.75f, 0.75f, C_RED); lCirc(1.0f, -6.6f, 0.9f, 0xffd84a);
    if (xmas) {
        float kh[] = { -1.6f, hy - 3.6f, 4.2f, hy - 3.8f, 3.4f, hy - 6.6f, 6.4f, hy - 8.4f };
        lPoly(kh, 4, 0xd8283c);
        lCaps(-1.9f, hy - 3.6f, 4.6f, hy - 3.8f, 0.8f, 0.8f, 0xf6f4f0);
        lCirc(6.6f, hy - 8.4f, 0.95f, 0xf6f4f0);
    }
    canvasEnd(th ? 0xb7a8ff : 0xe7dcc0, 0.75f);
    float t = fmodf(gtime, 2.f);
    if (t < 1.f) {
        float hx = sx - 24, hyy = sy - 50 - t * 14, a = 1 - t;
        circ(hx - 3, hyy, 3.6f, 0xff6fae, a); circ(hx + 3, hyy, 3.6f, 0xff6fae, a);
        float X[3] = { hx - 6.6f, hx + 6.6f, hx }, Y[3] = { hyy + 1, hyy + 1, hyy + 8 };
        poly(X, Y, 3, 0xff6fae, a);
    }
}

static void drawParticles() {
    for (const Particle& p : parts) {
        float a = clampf(p.life / p.max * 1.5f, 0, 1);
        float x = wsx(p.x), y = wsy(p.y);
        if (p.kind == 3) { float t = 1 - p.life / p.max; ringS(x, y, p.sz * SC * (0.25f + 0.75f * t), 3.f * (1 - t) + 0.6f, p.c, (1 - t) * 0.85f); }
        else if (p.kind == 1) { glow(x, y, 7.f, p.c, a * 0.8f); circ(x, y, 1.2f, 0xffffff, a); }
        else circ(x, y, p.sz * SC * 0.75f, p.c, a);
    }
}

// ---------------------------------------------------------------------
//  Interfaz
// ---------------------------------------------------------------------
static void fmtTime(int ms, char* out) {
    if (ms <= 0) { strcpy(out, "--.--"); return; }
    int s = ms / 1000, cs = (ms % 1000) / 10;
    if (s >= 60) sprintf(out, "%d:%02d.%02d", s / 60, s % 60, cs);
    else sprintf(out, "%d.%02d", s, cs);
}
static void ornament(float cx, float cy, uint32_t c, float a = 1.f, float half = 120.f) {
    caps(cx - half, cy, cx - 14, cy, 0.4f, 1.1f, c, a); caps(cx + 14, cy, cx + half, cy, 1.1f, 0.4f, c, a);
    float X[4] = { cx - 9, cx, cx + 9, cx }, Y[4] = { cy, cy - 6, cy, cy + 6 };
    poly(X, Y, 4, c, a);
    circ(cx - 20, cy, 2.f, c, a); circ(cx + 20, cy, 2.f, c, a);
}
static void panel(float x, float y, float w, float h) {
    rrect(x - 3, y - 3, w + 6, h + 6, 19, 0x000000, 0.35f);
    rrect(x, y, w, h, 16, 0x0a0e16, 0.88f);
    rrectStroke(x + 7, y + 7, w - 14, h - 14, 11, 1.2f, 0xcfd8d4, 0.45f);
    ornament(x + w / 2, y + 7, 0xe8dcc0, 0.9f, 90.f);
}
static const uint32_t MEDAL_C[4] = { 0x555f6a, 0xd08a4e, 0xd8dee6, 0xffd24a };
static void drawMedal(float x, float y, float r, int kind, bool on, float pop = 1.f) {
    r *= pop;
    if (on) {
        caps(x - r * 0.45f, y - r * 0.7f, x - r * 0.8f, y - r * 1.9f, r * 0.3f, r * 0.3f, 0xd8344a);
        caps(x + r * 0.45f, y - r * 0.7f, x + r * 0.8f, y - r * 1.9f, r * 0.3f, r * 0.3f, 0x2f5bd0);
        glow(x, y, r * 2.6f, MEDAL_C[kind], 0.22f);
    }
    circ(x, y, r + 2, C_INK);
    uint32_t c = on ? MEDAL_C[kind] : 0x2a3038;
    circ(x, y, r, c);
    circ(x, y, r * 0.7f, on ? lerpc(c, 0x000000, 0.2f) : 0x22272e);
    if (on) {
        float X[10], Y[10];
        for (int k = 0; k < 10; k++) { float a = -PI / 2 + k * PI / 5, rr = (k & 1) ? r * 0.22f : r * 0.5f; X[k] = x + cosf(a) * rr; Y[k] = y + sinf(a) * rr; }
        poly(X, Y, 10, lerpc(c, 0xffffff, 0.35f));
        ellip(x - r * 0.35f, y - r * 0.4f, r * 0.32f, r * 0.16f, -0.6f, 0xffffff, 0.55f);
    }
}
static void drawFragIcon(float x, float y, float s, bool on) {
    float X[4] = { x - 6 * s, x, x + 6 * s, x }, Y[4] = { y, y - 9 * s, y, y + 9 * s };
    if (on) {
        glow(x, y, 16 * s, 0xffe29a, 0.3f);
        poly(X, Y, 4, 0xffd98a);
        float Xh[3] = { X[0], x, x }, Yh[3] = { y, Y[1], Y[3] };
        poly(Xh, Yh, 3, 0xfff6dc);
    } else for (int k = 0; k < 4; k++) caps(X[k], Y[k], X[(k + 1) % 4], Y[(k + 1) % 4], 1.f, 1.f, 0x8a9aa8, 0.6f);
}
static void drawHUD() {
    fogBand(0, 78, 0x04060a, 0.8f, 0.0f);
    char buf[128], t[32];
    sprintf(buf, "%d-%d  ·  %s", curLevel < 5 ? 1 : 2, curLevel % 5 + 1, LEVELS[curLevel].name);
    text(buf, 24, 10, 19, 0xd9e6e0);
    for (size_t k = 0; k < frags.size(); k++) drawFragIcon(34.f + k * 24.f, 52, 1.f, frags[k].got);
    float dx = 34.f + frags.size() * 24.f + 16.f;
    if (pl.canDash) { glow(dx, 52, 16, 0xff6f7f, 0.35f); circ(dx, 52, 6, C_INK); circ(dx, 52, 4.6f, 0xff6f7f); circ(dx - 1.3f, 50.7f, 1.5f, 0xffffff, 0.8f); }
    else ringS(dx, 52, 4.6f, 1.6f, 0x8a9aa8, 0.7f);
    fmtTime((int)(levelTime * 1000), t);
    text(t, SW / 2, 4, 28, 0xffffff, 1);
    sprintf(buf, "Estilo  %d", runStyle);
    text(buf, (int)dx + 20, 42, 17, 0xcfe3dd);
    if (comboN >= 1) {
        float pz = 1.f + comboPulse * 1.6f;
        sprintf(buf, "Combo x%d   ×%.1f", comboN, comboMult());
        uint32_t cc = comboN >= 4 ? 0xffd98a : (comboN >= 2 ? 0x7ff3ff : 0xffffff);
        glow(SW / 2.f, 66, 60 * pz, cc, 0.12f);
        text(buf, SW / 2, 54, (int)(18 * pz), cc, 1, 0);
    }
    float prog = clampf((pl.x - startX) / std::max(1.f, goalX - startX), 0, 1);
    float x0 = SW / 2 - 110.f;
    rrect(x0, 44, 220, 4, 2, 0xffffff, 0.18f);
    rrect(x0, 44, std::max(4.f, 220 * prog), 4, 2, C_HAIR, 0.9f);
    circ(x0 + 220 * prog, 46, 5, C_INK); circ(x0 + 220 * prog, 46, 4, C_HAIR); circ(x0 + 220 * prog, 46, 1.6f, 0xffffff);
    circ(x0 + 232, 46, 5, C_INK); circ(x0 + 232, 46, 4, 0xffd84a);
    sprintf(buf, "Muertes  %d", deathsLevel);
    text(buf, SW - 24, 10, 19, 0xff9db5, 2);
    float secs = levelTime;
    int kind = secs <= GOLD_T[curLevel] ? 3 : (secs <= SILVER_T[curLevel] ? 2 : 1);
    if (kind == 3) sprintf(buf, "Oro  %.1f", GOLD_T[curLevel]);
    else if (kind == 2) sprintf(buf, "Plata  %.1f", SILVER_T[curLevel]);
    else sprintf(buf, "Bronce");
    int w = textW(buf, 17);
    drawMedal((float)(SW - 42 - w), 52, 7, kind, true);
    text(buf, SW - 24, 42, 17, kind == 3 ? 0xffe08a : (kind == 2 ? 0xdfe6ee : 0xe0a070), 2);
}

static void drawTurret(const Turret& t, int th) {
    float x = wsx(t.c * 16.f), y = wsy(t.r * 16.f);
    if (x < -50 || x > SW + 50) return;
    float chg = turretCharge(t, levelTime), cx = x + 16, cy = y + 16;
    uint32_t gc = th ? 0x3cf0ff : 0xffb35c;
    caps(cx, cy, cx + t.dx * 19, cy + t.dy * 19, 7.5f, 6.5f, THc[th].ink);
    caps(cx, cy, cx + t.dx * 17, cy + t.dy * 17, 5.5f, 4.5f, 0x3a3652);
    rrect(x + 3, y + 3, 26, 26, 9, THc[th].ink);
    rrect(x + 5, y + 5, 22, 22, 7, 0x2e2b44);
    rrect(x + 7, y + 6, 18, 6, 3, 0x4f4a6c, 0.8f);
    float e = chg > 0.7f ? (chg - 0.7f) / 0.3f : 0.f;
    circ(cx, cy, 5.5f, 0x140c10);
    circ(cx, cy, 3.8f, gc, 0.4f + 0.6f * e);
    glow(cx, cy, 14 + 20 * e, gc, 0.2f + 0.5f * e);
}
static void drawShots(int th) {
    uint32_t c = th ? 0x7ff3ff : 0xffc27a;
    for (const Turret& t : turrets)
        forShots(t, levelTime, [&](float x, float y, float) {
            float sx = wsx(x), sy = wsy(y);
            if (sx < -30 || sx > SW + 30) return;
            caps(sx, sy, sx - t.dx * 20, sy - t.dy * 20, 4.f, 1.f, c, 0.35f);
            glow(sx, sy, 22, c, 0.5f);
            circ(sx, sy, 6.f, THc[th].ink); circ(sx, sy, 4.5f, c); circ(sx - 1.2f, sy - 1.2f, 1.8f, 0xffffff);
        });
}
static void drawDrip(const Drip& d, int th) {
    DripState ds = dripState(d, levelTime);
    float x = wsx(d.c * 16 + 8.f);
    if (x < -30 || x > SW + 30) return;
    uint32_t col = th ? 0x9fe8ff : 0xb7c6cc, sh = th ? 0x4a7fa8 : 0x6b7d86;
    ellip(x, wsy(d.r * 16.f) + 1, 10, 4, 0, THc[th].ink);
    if (ds.phase == 3) {
        if (ds.a < 0.35f) {
            float gy = wsy(ds.y + 14), k1 = 1 - ds.a / 0.35f;
            for (int k = 0; k < 6; k++) {
                float a = -PI * (0.1f + 0.8f * k / 5.f), r = ds.a * 140.f;
                circ(x + cosf(a) * r, gy + sinf(a) * r + ds.a * ds.a * 500.f, 2.4f, col, k1);
            }
        }
        return;
    }
    float sc = ds.phase == 0 ? ds.a : 1.f;
    float jx = ds.phase == 1 ? (frand() - 0.5f) * 3.f : 0.f;
    float ty = wsy(ds.y), L = 28.f * sc, W = 8.f * sc;
    if (ds.phase == 2) caps(x, ty - 14, x, ty + 6, 4.f, 1.f, col, 0.25f);
    float X1[3] = { x + jx - W - 2, x + jx + W + 2, x + jx }, Y1[3] = { ty - 1, ty - 1, ty + L + 3 };
    poly(X1, Y1, 3, THc[th].ink);
    float X2[3] = { x + jx - W, x + jx + W, x + jx }, Y2[3] = { ty, ty, ty + L };
    poly(X2, Y2, 3, sh);
    float X3[3] = { x + jx - W, x + jx, x + jx }, Y3[3] = { ty, ty, ty + L };
    poly(X3, Y3, 3, col);
    if (th) glow(x, ty + L * 0.5f, 18, 0x7ff3ff, 0.15f);
}
static void drawFrag(const Frag& f, int th) {
    float x = wsx(f.x), y = wsy(f.y) + sinf(gtime * 2.5f + f.x) * 3.f;
    if (x < -30 || x > SW + 30) return;
    if (f.got) { drawFragIcon(x, y, 1.1f, false); return; }
    glow(x, y, 32, 0xffe29a, 0.32f + 0.1f * sinf(gtime * 4.f));
    float s = 1.f + 0.08f * sinf(gtime * 5.f);
    float Xi[4] = { x - 10 * s, x, x + 10 * s, x }, Yi[4] = { y, y - 14.5f * s, y, y + 14.5f * s };
    poly(Xi, Yi, 4, THc[th].ink);
    float X[4] = { x - 8 * s, x, x + 8 * s, x }, Y[4] = { y, y - 12 * s, y, y + 12 * s };
    poly(X, Y, 4, 0xffd98a);
    float Xh[3] = { x - 8 * s, x, x }, Yh[3] = { y, y - 12 * s, y + 12 * s };
    poly(Xh, Yh, 3, 0xfff6dc);
    float a = gtime * 2.f;
    caps(x + cosf(a) * 15, y + sinf(a) * 15 - 5, x + cosf(a) * 15, y + sinf(a) * 15 + 5, 0.9f, 0.2f, 0xffffff, 0.8f);
    caps(x + cosf(a) * 15 - 5, y + sinf(a) * 15, x + cosf(a) * 15 + 5, y + sinf(a) * 15, 0.9f, 0.2f, 0xffffff, 0.8f);
}
static void drawCrystal(int c, int r, int th) {
    float x = wsx(c * 16 + 8.f), y = wsy(r * 16 + 8.f) + sinf(gtime * 3.f + c) * 2.f;
    float X[4] = { x - 8, x, x + 8, x }, Y[4] = { y, y - 12, y, y + 12 };
    if (crumbleS[r][c] == 2) { for (int k = 0; k < 4; k++) caps(X[k], Y[k], X[(k + 1) % 4], Y[(k + 1) % 4], 0.8f, 0.8f, 0x9fe8ff, 0.3f); return; }
    glow(x, y, 28, 0x9fe8ff, 0.4f);
    float Xi[4] = { x - 10, x, x + 10, x }, Yi[4] = { y, y - 14.5f, y, y + 14.5f };
    poly(Xi, Yi, 4, THc[th].ink);
    poly(X, Y, 4, 0x5fc8ff);
    float Xh[3] = { x - 8, x, x }, Yh[3] = { y, y - 12, y + 12 };
    poly(Xh, Yh, 3, 0xd8f6ff);
}
static void drawTrail() {
    for (const TrailPt& t : trail) {
        float a = clampf(t.life / 0.22f, 0, 1) * 0.42f;
        float x = wsx(t.x), y = wsy(t.y);
        ellip(x, y - 13, 8, 12, 0, C_HAIR, a * 0.8f);
        circ(x + t.face * 2, y - 31, 11, C_HAIR, a);
    }
}

static int playerPose() {
    if (!pl.ground) {
        if (pl.wall && pl.vy > 0) return 4;
        return pl.vy < 0 ? 2 : 3;
    }
    return fabsf(pl.vx) > 20 ? 1 : 0;
}

static void drawWorld(bool hud, bool post) {
    int th = LEVELS[curLevel].theme;
    drawBackground(th, camX);
    drawSawPaths(th);
    int cF = std::max(0, (int)floorf(camX / TS) - 1), cL = std::min(LWc - 1, (int)floorf((camX + VW) / TS) + 1);
    for (int r = 0; r < LH; r++) for (int c = cF; c <= cL; c++) {
        char ch = grid[r][c];
        if (ch == '#' || ch == 'L' || ch == 'T') drawTerrainTile(c, r, th);
    }
    for (int r = 0; r < LH; r++) for (int c = cF; c <= cL; c++) if (grid[r][c] == '#') drawTerrainDecor(c, r, th);
    for (int r = 0; r < LH; r++) for (int c = cF; c <= cL; c++) {
        char ch = grid[r][c];
        if (ch == 'C') drawCrumble(c, r, th);
        else if (ch == 'B') drawSpring(c, r, th);
        else if (ch == 'D') drawCrystal(c, r, th);
        else if (ch == '^' || ch == 'v' || ch == '>' || ch == '<') drawSpikeTile(c, r, ch, th);
    }
    if (xmas) {   // arbol junto a Kuro, en el lado con suelo
        int gr = (int)(goalY / TS);
        for (int side = 1; side >= -1; side -= 2) {
            float tx = goalX + side * 38.f;
            int c0 = (int)((tx - 18) / TS), c1 = (int)((tx + 18) / TS);
            if (solidAt(c0, gr) && solidAt(c1, gr) && !solidAt(c0, gr - 1) && !solidAt(c1, gr - 1)) { drawXmasTree(wsx(tx), wsy(goalY), 1.f); break; }
        }
    }
    for (const Turret& t : turrets) drawTurret(t, th);
    for (const Laser& l : lasers) drawEmitter(l, th);
    drawLasers();
    for (const Drip& d : drips) drawDrip(d, th);
    for (const Saw& s : saws) {
        float dirv = s.type == SAW_ORBIT ? s.w : (s.v != 0 ? s.v : 1.f);
        drawSaw(wsx(s.x), wsy(s.y), gtime * (dirv < 0 ? -9.f : 9.f), th);
    }
    drawShots(th);
    for (const Frag& f : frags) drawFrag(f, th);
    drawKuro(wsx(goalX), wsy(goalY), th, state == ST_WIN);
    if (pl.alive) {
        float fx = pl.x + PW / 2, fy = pl.y + PH;
        for (int k = 0; k < 8; k++) {
            int rr = (int)floorf((fy + k * 16 + 0.1f) / TS);
            if (solidAt((int)floorf(fx / TS), rr)) {
                float gy = rr * 16.f, a = clampf(1 - (gy - fy) / 110.f, 0, 1);
                if (a > 0) ellip(wsx(fx), wsy(gy) - 1, 13 * (0.6f + 0.4f * a), 3.5f, 0, 0x000000, 0.45f * a);
                break;
            }
        }
        glow(wsx(fx), wsy(pl.y + 2), 70, th ? 0xff7fc4 : 0xffd9b0, 0.06f);
        drawTrail();
        int pose = playerPose();
        if (pl.dashT > 0) pose = 3;
        int face = pose == 4 ? -pl.wall : pl.face;
        drawAkari(wsx(fx), wsy(fy), face, pl.sx, pl.sy, pose, pl.anim);
        if (pl.canDash && state == ST_PLAY) glow(wsx(scarf.x[3]), wsy(scarf.y[3]), 16, 0xff6f7f, 0.3f + 0.1f * sinf(gtime * 6.f));
    }
    drawParticles();
    if (state != ST_WIN) for (const Popup& p : popups) {
        float a = clampf(p.life / 0.3f, 0, 1), k = 1 - p.life / p.max;
        int px = (int)(p.px * (1.f + 0.4f * clampf(1 - k / 0.12f, 0, 1)));
        text(p.t, (int)wsx(p.x) + 1, (int)wsy(p.y) + 1, px, 0x05070c, 1, 0);
        text(p.t, (int)wsx(p.x), (int)wsy(p.y), px, lerpc(0x101418, p.c, a), 1, 0);
    }
    drawForeground(th, camX);
    if (post) applyVignette();
    if (flashT > 0) FR(0, 0, SW, SH, 0xffffff, flashT / 0.07f * 0.4f);
    if (hud) drawHUD();
}

static std::vector<uint32_t> pauseBuf;
static bool pauseCached = false;
static void drawGame() {
    if (state == ST_PAUSE) {
        if (!pauseCached) {
            drawWorld(true, true);
            blurFB(5); blurFB(5);
            fogBand(0, SH, 0x05070c, 0.45f, 0.45f);
            pauseBuf.assign(FB, FB + (size_t)SW * SH);
            pauseCached = true;
        } else memcpy(FB, pauseBuf.data(), (size_t)SW * SH * 4);
        panel(430, 240, 420, 230);
        text("Pausa", SW / 2, 272, 54, 0xf3ead8, 1, 1);
        text("Enter  seguir", SW / 2, 360, 19, 0xd9e6e0, 1);
        text("R  reiniciar        Esc  menú", SW / 2, 400, 19, 0xd9e6e0, 1);
        return;
    }
    pauseCached = false;
    drawWorld(true, true);
    if (bannerT > 0 && state == ST_PLAY) {
        float a = std::min(clampf(bannerT / 0.6f, 0, 1), clampf((1.8f - bannerT) / 0.25f, 0, 1));
        fogBand(240, 330, 0x05070c, 0.f, 0.6f * a); fogBand(330, 420, 0x05070c, 0.6f * a, 0.f);
        if (a > 0.12f) {
            char buf[32]; sprintf(buf, "%d-%d", curLevel < 5 ? 1 : 2, curLevel % 5 + 1);
            text(buf, SW / 2, 256, 26, lerpc(0x101418, 0xcfe3dd, a), 1, 2, true);
            text(LEVELS[curLevel].name, SW / 2, 288, 60, lerpc(0x101418, 0xf3ead8, a), 1, 1);
            ornament(SW / 2.f, 372, 0xe8dcc0, a, 200.f);
        }
    }
    if (state == ST_WIN && winT > 0.35f) {
        panel(320, 108, 640, 490);
        text("¡Kuro rescatado!", SW / 2, 146, 46, 0xffd98a, 1, 1);
        ornament(SW / 2.f, 214, 0xe8dcc0, 0.55f, 170.f);
        char t[32], b[32], d[16];
        fmtTime(lastTimeMs, t); fmtTime(bestMs[curLevel], b); sprintf(d, "%d", deathsLevel);
        const char* lab[3] = { "Tiempo", "Récord", "Muertes" };
        const char* val[3] = { t, b, d };
        uint32_t vc[3] = { 0xffffff, (newRecord && fmodf(gtime, 0.6f) < 0.35f) ? 0x7ff3ffu : 0xf4c8dcu, 0xff9db5 };
        for (int k = 0; k < 3; k++) {
            text(lab[k], SW / 2 - 24, 232 + k * 36, 22, 0xa9b8b4, 2, 2, true);
            text(val[k], SW / 2 + 24, 230 + k * 36, 24, vc[k], 0, 0);
        }
        if (newRecord) text("¡Nuevo récord!", SW / 2 + 190, 270, 18, 0x7ff3ff, 1, 2, true);
        {   // puntos con contador animado
            float k = clampf((winT - 0.4f) / 0.85f, 0, 1); k = 1 - (1 - k) * (1 - k);
            char pb[48]; sprintf(pb, "%d", (int)(lastScore * k));
            bool flash = newScoreRec && winT > 1.25f;
            float pz = flash ? 1.f + 0.25f * clampf(1 - (winT - 1.25f) / 0.25f, 0, 1) : 1.f;
            text("Puntos", SW / 2 - 24, 338, 22, 0xa9b8b4, 2, 2, true);
            if (flash) glow(SW / 2.f + 70, 352, 90, 0xffd98a, 0.18f);
            text(pb, SW / 2 + 24, 332, (int)(30 * pz), flash ? 0xffd98a : 0xffffff, 0, 0);
            if (flash) text(newTotalRec ? "¡Nuevo récord total!" : "¡Récord de puntos!", SW / 2 + 215, 342, 18,
                            fmodf(gtime, 0.5f) < 0.3f ? 0xffd98a : 0xff8fc4, 1, 2, true);
            if (comboMax >= 2) { char cb[40]; sprintf(cb, "Mejor combo  x%d", comboMax); text(cb, SW / 2 - 190, 342, 16, 0x7ff3ff, 1); }
        }
        const float showAt[3] = { 0.65f, 0.9f, 1.15f };
        for (int k = 1; k <= 3; k++) {
            float mx = SW / 2.f + (k - 2) * 96.f, my = 440.f;
            bool shown = winShown >= k, lit = shown && winMedal >= k;
            float pop = shown ? 1.f + 0.45f * clampf(1.f - (winT - showAt[k - 1]) / 0.2f, 0, 1) : 1.f;
            drawMedal(mx, my, 22, k, lit, pop);
            char tg[32];
            if (k == 1) strcpy(tg, "Meta"); else sprintf(tg, "%.1f s", k == 2 ? SILVER_T[curLevel] : GOLD_T[curLevel]);
            text(tg, (int)mx, 472, 15, lit ? 0xf3ead8 : 0x7a8894, 1);
        }
        for (size_t k = 0; k < frags.size(); k++) drawFragIcon(SW / 2.f - 24 + k * 24.f, 514, 1.2f, frags[k].got && winT > 1.3f);
        if (winPerfect && winT > 1.45f) text("¡Perfecto!", SW / 2 + 150, 498, 26, 0x7ff3ff, 1, 1);
        else if (newMedal && winMedal == 3 && winT > 1.3f) text("¡Medalla de oro!", SW / 2 + 160, 500, 22, 0xffd98a, 1, 1);
        text(curLevel + 1 < NL ? "Enter  siguiente nivel        R  repetir        Esc  menú" : "Enter  continuar        R  repetir",
             SW / 2, 560, 17, 0xb8c6c2, 1);
    }
}

static void drawGroundStrip(int y0, int th) {
    const Theme& T = THc[th];
    for (int y = y0; y < SH; y++) {
        float de = y - y0 + 0.5f;
        float rim = clampf(1.f - (de - 2.f) / 8.f, 0, 1);
        for (int x = 0; x < SW; x++) {
            uint32_t col = rockPal[th][noiseAt(x, y)];
            if (rim > 0) col = lerpc(col, T.rim, rim * rim * 0.5f);
            if (de < 2.4f) col = lerpc(col, T.ink, clampf(2.4f - de, 0, 1));
            FB[(size_t)y * SW + x] = col;
        }
    }
    for (int c = 0; c < SW / 32; c++) decorTop(c * 32.f, (float)y0, c, 3, th, false, false);
}

static float titleAnim = 0;
static void drawTitle() {
    camX = 0; shx = shy = 0;
    setThemeMix(0, 0.f);
    drawBackground(0, gtime * 14.f);
    drawGroundStrip(612, 0);
    titleAnim += 0.016f * 9.f;
    updateChains(260, 298, 1, 1, 1, 200);
    drawAkari(520, 612, 1, 1, 1, 1, titleAnim);
    if (xmas) drawXmasTree(880, 612, 1.1f);
    drawKuro(780, 612, 0, false);
    drawForeground(0, gtime * 14.f);
    applyVignette();
    glow(SW / 2.f, 96, 340, 0xffb3d1, 0.10f);
    text("Akari Dash", SW / 2, 26, 96, 0xf6efe3, 1, 1, false, 0x07090e, 2);
    text(xmas ? "Edición navideña  ·  Rescata a Kuro" : "Rescata a Kuro", SW / 2, 138, 26, 0xffd98a, 1, 2, true);
    ornament(SW / 2.f, 184, 0xe8dcc0, 0.7f, 150.f);
    const char* worlds[2] = { "Mundo 1  ·  Bosque de bambú", "Mundo 2  ·  Ciudad de neón" };
    for (int row = 0; row < 2; row++) {
        int ly = 200 + row * 150;
        text(worlds[row], 116, ly, 18, 0xcfe3dd, 0, 2, true);
        for (int col = 0; col < 5; col++) {
            int i = row * 5 + col;
            float bx = 116.f + col * 212.f, by = ly + 28.f;
            bool un = unlocked(i), s = i == sel;
            float lift = s ? -3.f + sinf(gtime * 5.f) * 2.f : 0.f;
            if (s) glow(bx + 100, by + 48 + lift, 150, 0xffd98a, 0.07f);
            rrect(bx, by + lift, 200, 96, 12, 0x060a10, 0.74f);
            uint32_t bc = s ? 0xffd98a : (un ? (bestMs[i] ? 0x7fc9a6 : 0x8a9aa8) : 0x3a4048);
            rrectStroke(bx, by + lift, 200, 96, 12, s ? 2.5f : 1.2f, bc, s ? 1.f : 0.75f);
            char num[8]; sprintf(num, "%d-%d", row + 1, col + 1);
            int ty = (int)(by + lift);
            text(num, (int)bx + 100, ty + 6, 28, un ? 0xf6efe3 : 0x55606a, 1, 1);
            if (un) {
                text(LEVELS[i].name, (int)bx + 100, ty + 40, 16, 0xf0c8d8, 1);
                char t[32]; fmtTime(bestMs[i], t);
                text(t, (int)bx + 100, ty + 64, 15, bestMs[i] ? 0x8fe0b8 : 0x7a8894, 1);
                drawMedal(bx + 24, by + lift + 74, 8, medalBest[i], medalBest[i] > 0);
                drawFragIcon(bx + 160, by + lift + 74, 0.7f, fragBest[i] > 0);
                char fb[8]; sprintf(fb, "%d/3", fragBest[i]);
                text(fb, (int)bx + 170, ty + 65, 14, fragBest[i] == 3 ? 0xffd98a : 0x9aa8b4);
                if (perfectBest[i]) rrectStroke(bx + 4, by + lift + 4, 192, 88, 9, 1.2f, 0x7ff3ff, 0.8f);
            } else {
                rrectStroke(bx + 93, by + lift + 44, 14, 18, 7, 2.5f, 0x55606a);
                rrect(bx + 88, by + lift + 54, 24, 18, 4, 0x55606a);
            }
        }
    }
    char d[64]; sprintf(d, "Muertes totales  %d", deathsTotal);
    text(d, SW - 24, 14, 17, 0xff9db5, 2);
    sprintf(d, "Puntuación  %d", totalBest);
    text(d, 24, 14, 17, 0xffd98a);
    text("← →  elegir      Enter  jugar      M  música      N  navidad      F11  pantalla completa      Esc  salir", SW / 2, 684, 16, 0xb8c6c2, 1);
}

static void drawEnd() {
    camX = 0; shx = shy = 0;
    setThemeMix(1, 0.5f);
    drawBackground(1, gtime * 14.f);
    drawGroundStrip(612, 1);
    updateChains(260, 298, 1, 1, 1, 0);
    drawAkari(520, 612, 1, 1, 1, 0, 0);
    if (xmas) drawXmasTree(680, 612, 1.2f);
    drawKuro(566, 612, 1, true);
    applyVignette();
    text("¡Has rescatado a Kuro!", SW / 2, 100, 64, 0xffd98a, 1, 1);
    ornament(SW / 2.f, 196, 0xe8dcc0, 0.7f, 180.f);
    int sum = 0; for (int i = 0; i < NL; i++) sum += bestMs[i];
    char t[32], line[96]; fmtTime(sum, t);
    sprintf(line, "Suma de récords   %s", t); text(line, SW / 2, 230, 28, 0xffffff, 1);
    sprintf(line, "Muertes totales   %d", deathsTotal); text(line, SW / 2, 272, 28, 0xff9db5, 1);
    int golds = 0, fr = 0;
    for (int i = 0; i < NL; i++) { golds += medalBest[i] == 3; fr += fragBest[i]; }
    sprintf(line, "Medallas de oro   %d / %d          Fragmentos   %d / %d", golds, NL, fr, NL * 3);
    text(line, SW / 2, 314, 22, 0xffd98a, 1);
    sprintf(line, "Puntuación total   %d", totalBest);
    text(line, SW / 2, 350, 30, 0xffffff, 1, 1);
    text("Gracias por jugar. ¿Puedes bajar tus tiempos?", SW / 2, 404, 22, 0xcfd8d4, 1, 2, true);
    text("Enter  volver al menú", SW / 2, 456, 22, 0x7ff3ff, 1);
}

// =====================================================================
//  BUCLE PRINCIPAL
// =====================================================================
static void startTrans(int act, int arg) {
    if (transPhase == 1) return;
    transPhase = 1; transT = 0; transAct = act; transArg = arg;
}
static void doTransAct() {
    if (transAct == 1) loadLevel(transArg);
    else if (transAct == 2) { state = ST_TITLE; sel = transArg; }
    else if (transAct == 3) state = ST_END;
}
static void frameUpdate(float frameDt) {
    pollPad();
    static float acc = 0;
    float rdt = frameDt;
    if (hitstopT > 0) { hitstopT -= frameDt; rdt = 0; }
    else if (slowT > 0) { slowT -= frameDt; rdt *= 0.35f; }
    acc += rdt;
    if (lightningT > 0) lightningT -= frameDt;
    if (transPhase == 1) { transT += frameDt / 0.3f; if (transT >= 1) { transT = 1; doTransAct(); transPhase = 2; acc = 0; } }
    else if (transPhase == 2) { transT -= frameDt / 0.35f; if (transT <= 0) { transT = 0; transPhase = 0; } }
    if (kp['M']) musicOn = !musicOn;
    if (kp['N']) { xmas = !xmas; pauseCached = false; }

    if (transPhase == 1) {
    } else if (state == ST_TITLE) {
        musicTheme = 0;
        if (pLeft()) { sel = (sel + NL - 1) % NL; playSfx(S_SELECT); }
        if (pRight()) { sel = (sel + 1) % NL; playSfx(S_SELECT); }
        if (pUp() || pDown()) { sel = (sel + 5) % NL; playSfx(S_SELECT); }
        if (pConfirm()) { if (unlocked(sel)) { playSfx(S_WIN); startTrans(1, sel); } else playSfx(S_DIE); }
    } else if (state == ST_END) {
        if (pConfirm()) startTrans(2, 0);
    } else if (state == ST_PAUSE) {
        if (kp[VK_RETURN] || padP(PAD_JUMP) || padP(PAD_START)) state = ST_PLAY;
        else if (pRestart()) { resetRun(); state = ST_PLAY; }
        else if (kp[VK_ESCAPE] || padP(PAD_BACK)) startTrans(2, curLevel);
    } else if (state == ST_WIN) {
        if (winT > 0.35f) {
            if (kp[VK_RETURN] || kp[VK_SPACE] || padP(PAD_JUMP) || padP(PAD_START)) {
                if (curLevel + 1 < NL) startTrans(1, curLevel + 1);
                else startTrans(3, 0);
            } else if (pRestart()) startTrans(1, curLevel);
            else if (kp[VK_ESCAPE] || padP(PAD_BACK)) startTrans(2, std::min(curLevel + 1, NL - 1));
        }
    } else {   // PLAY / DEAD
        if (pBack()) { state = ST_PAUSE; }
        else if (pRestart()) { resetRun(); state = ST_PLAY; }
        else if (state == ST_PLAY) {
            if (pJump()) pl.jbuf = JBUF;
            if (pDash()) pl.dbuf = 0.1f;
        }
    }

    int steps = 0;
    while (acc >= DT && steps < 10) {
        acc -= DT; steps++;
        gtime += DT;
        int th = (state == ST_TITLE) ? 0 : (state == ST_END ? 1 : LEVELS[curLevel].theme);
        updateAmbient(DT, th);
        if (state == ST_PAUSE || state == ST_TITLE || state == ST_END) continue;
        updateParticles(DT);
        for (TrailPt& t : trail) t.life -= DT;
        for (Popup& p : popups) { p.life -= DT; p.y -= 38.f * DT; }
        popups.erase(std::remove_if(popups.begin(), popups.end(), [](const Popup& p) { return p.life <= 0; }), popups.end());
        comboPulse = std::max(0.f, comboPulse - DT);
        trail.erase(std::remove_if(trail.begin(), trail.end(), [](const TrailPt& t) { return t.life <= 0; }), trail.end());
        flashT = std::max(0.f, flashT - DT);
        shakeT = std::max(0.f, shakeT - DT);
        bannerT = std::max(0.f, bannerT - DT);
        if (LEVELS[curLevel].theme == 1 && curLevel % 5 >= 2 && frand() < DT * 0.16f) lightningT = 0.35f;
        if (state == ST_PLAY) {
            levelTime += DT;
            updateSaws(levelTime);
            updateCrumbles(DT);
            playerStep(DT);
            if (pl.alive) {
                int pose = playerPose();
                int face = pose == 4 ? -pl.wall : pl.face;
                updateChains(pl.x + PW / 2, pl.y + PH, face, pl.sx, pl.sy, pl.vx);
                updateCamera(DT, false);
            }
        } else if (state == ST_DEAD) {
            levelTime += DT;
            updateSaws(levelTime);
            updateCrumbles(DT);
            deadT -= DT;
            if (deadT <= 0) { resetRun(); state = ST_PLAY; }
        } else if (state == ST_WIN) {
            winT += DT;
            int want = winT > 1.15f ? 3 : (winT > 0.9f ? 2 : (winT > 0.65f ? 1 : 0));
            while (winShown < want) { winShown++; if (winShown <= winMedal) playSfx(S_MEDAL); }
            if (!scoreFx && winT > 1.25f) {
                scoreFx = true;
                if (newScoreRec) {
                    playSfx(S_FRAG); addShake(3.f, 0.2f);
                    static const uint32_t cols[] = { 0xffd98a, 0x7ff3ff, 0xff8fc4, 0xffffff };
                    float wx = camX + (SW / 2.f) / SC, wy = (330.f - OY) / SC;
                    burst(wx, wy, 40, cols, 4, 200.f, 200.f, 1, 0.9f);
                }
            }
        }
    }
    if (acc > DT * 10) acc = 0;
    if (shakeT > 0) {
        float m = shakeMag * clampf(shakeT / shakeDur, 0, 1);
        shx = (int)lroundf((frand() * 2 - 1) * m); shy = (int)lroundf((frand() * 2 - 1) * m);
    } else { shx = shy = 0; }
    memset(kp, 0, sizeof(kp));
}

// cortinilla de tinta en forma de iris entre pantallas
static void drawTransition() {
    if (transPhase == 0) return;
    float t = transT; t = t * t * (3 - 2 * t);
    float maxR = sqrtf(SW * SW / 4.f + SH * SH / 4.f) + 4.f;
    float R = (1 - t) * maxR, cx = SW / 2.f, cy = SH / 2.f;
    const uint32_t ink = 0x06050c, rim = 0xff6fae;
    for (int y = 0; y < SH; y++) {
        uint32_t* row = FB + (size_t)y * SW;
        float dy = y + 0.5f - cy;
        if (fabsf(dy) >= R) { for (int x = 0; x < SW; x++) row[x] = ink; continue; }
        float h = sqrtf(R * R - dy * dy), xa = cx - h, xb = cx + h;
        int ia = (int)floorf(xa), ib = (int)floorf(xb);
        for (int x = 0; x < std::min(ia, SW); x++) row[x] = ink;
        for (int x = std::max(ib + 1, 0); x < SW; x++) row[x] = ink;
        if (ia >= 0 && ia < SW) row[ia] = mixc(row[ia], ink, (int)((xa - ia) * 256));
        if (ib >= 0 && ib < SW) row[ib] = mixc(row[ib], ink, (int)((ib + 1 - xb) * 256));
        for (int k = 1; k <= 4; k++) {
            int xl = ia + k, xr = ib - k;
            float a = 0.5f * (1 - k / 5.f) * (t > 0.02f ? 1.f : 0.f);
            if (xl >= 0 && xl < SW && xl < xr) row[xl] = mixc(row[xl], rim, (int)(a * 256));
            if (xr >= 0 && xr < SW && xr > xl) row[xr] = mixc(row[xr], rim, (int)(a * 256));
        }
    }
}

static void frameDraw() {
    if (state == ST_TITLE) drawTitle();
    else if (state == ST_END) drawEnd();
    else drawGame();
    drawTransition();
}

// =====================================================================
//  WIN32
// =====================================================================
static HWND hwnd;
static bool running = true, fullscreen = false;
static WINDOWPLACEMENT prevPlace = { sizeof(prevPlace) };

static void present(HDC dc) {
    RECT rc; GetClientRect(hwnd, &rc);
    int cw = rc.right, ch = rc.bottom;
    if (cw <= 0 || ch <= 0) return;
    float s = std::min(cw / (float)SW, ch / (float)SH);
    int dw = (int)(SW * s), dh = (int)(SH * s), dx = (cw - dw) / 2, dy = (ch - dh) / 2;
    PatBlt(dc, 0, 0, cw, dy, BLACKNESS); PatBlt(dc, 0, dy + dh, cw, ch - dy - dh, BLACKNESS);
    PatBlt(dc, 0, 0, dx, ch, BLACKNESS); PatBlt(dc, dx + dw, 0, cw - dx - dw, ch, BLACKNESS);
    if (dw == SW && dh == SH) BitBlt(dc, dx, dy, SW, SH, memDC, 0, 0, SRCCOPY);
    else {
        SetStretchBltMode(dc, HALFTONE); SetBrushOrgEx(dc, 0, 0, nullptr);
        StretchBlt(dc, dx, dy, dw, dh, memDC, 0, 0, SW, SH, SRCCOPY);
    }
}

static void toggleFullscreen() {
    DWORD style = GetWindowLong(hwnd, GWL_STYLE);
    if (!fullscreen) {
        MONITORINFO mi = { sizeof(mi) };
        if (GetWindowPlacement(hwnd, &prevPlace) && GetMonitorInfo(MonitorFromWindow(hwnd, MONITOR_DEFAULTTOPRIMARY), &mi)) {
            SetWindowLong(hwnd, GWL_STYLE, style & ~WS_OVERLAPPEDWINDOW);
            SetWindowPos(hwnd, HWND_TOP, mi.rcMonitor.left, mi.rcMonitor.top, mi.rcMonitor.right - mi.rcMonitor.left,
                         mi.rcMonitor.bottom - mi.rcMonitor.top, SWP_NOOWNERZORDER | SWP_FRAMECHANGED);
        }
    } else {
        SetWindowLong(hwnd, GWL_STYLE, style | WS_OVERLAPPEDWINDOW);
        SetWindowPlacement(hwnd, &prevPlace);
        SetWindowPos(hwnd, nullptr, 0, 0, 0, 0, SWP_NOMOVE | SWP_NOSIZE | SWP_NOZORDER | SWP_NOOWNERZORDER | SWP_FRAMECHANGED);
    }
    fullscreen = !fullscreen;
}

static LRESULT CALLBACK WndProc(HWND h, UINT m, WPARAM w, LPARAM l) {
    switch (m) {
        case WM_CLOSE: running = false; return 0;
        case WM_DESTROY: PostQuitMessage(0); return 0;
        case WM_KEYDOWN: case WM_SYSKEYDOWN:
            if (w < 256) { if (!(l & (1 << 30))) kp[w] = true; kd[w] = true; }
            if (w == VK_F11 && !(l & (1 << 30))) toggleFullscreen();
            if (w == VK_RETURN && (l & (1 << 29)) && !(l & (1 << 30))) { toggleFullscreen(); kp[VK_RETURN] = false; }
            if (w == VK_ESCAPE && state == ST_TITLE && !(l & (1 << 30))) running = false;
            if (m == WM_SYSKEYDOWN && w != VK_F4) return 0;
            break;
        case WM_KEYUP: case WM_SYSKEYUP:
            if (w < 256) kd[w] = false;
            break;
        case WM_KILLFOCUS:
            memset(kd, 0, sizeof(kd));
            if (state == ST_PLAY) state = ST_PAUSE;
            break;
        case WM_PAINT: { PAINTSTRUCT ps; HDC dc = BeginPaint(h, &ps); present(dc); EndPaint(h, &ps); return 0; }
        case WM_ERASEBKGND: return 1;
    }
    return DefWindowProcA(h, m, w, l);
}

// =====================================================================
//  HERRAMIENTAS DE PRUEBA (linea de comandos)
//    --check archivo.txt              valida los niveles
//    --map N archivo.bmp              dibuja el nivel N completo
//    --solve N archivo.txt [q] [wps]  el bot busca como superar el nivel N
// =====================================================================
static void writeBMP(const char* path, const uint32_t* px, int w, int h) {
    FILE* f = fopen(path, "wb"); if (!f) return;
    uint32_t dataSize = (uint32_t)w * h * 4;
    BITMAPFILEHEADER fh = {}; BITMAPINFOHEADER ih = {};
    fh.bfType = 0x4D42; fh.bfOffBits = sizeof(fh) + sizeof(ih); fh.bfSize = fh.bfOffBits + dataSize;
    ih.biSize = sizeof(ih); ih.biWidth = w; ih.biHeight = h; ih.biPlanes = 1; ih.biBitCount = 32; ih.biCompression = BI_RGB;
    fwrite(&fh, sizeof(fh), 1, f); fwrite(&ih, sizeof(ih), 1, f);
    for (int y = h - 1; y >= 0; y--) fwrite(px + (size_t)y * w, 4, w, f);
    fclose(f);
}
static int checkLevels(const char* outPath) {
    FILE* f = fopen(outPath, "w"); if (!f) return 1;
    int errors = 0;
    for (int i = 0; i < NL; i++) {
        if (LEVELS[i].W > MAXW) { fprintf(f, "Nivel %d demasiado ancho\n", i + 1); errors++; continue; }
        LWc = LEVELS[i].W; saws.clear(); lasers.clear();
        for (int r = 0; r < LH; r++) for (int c = 0; c < MAXW; c++) grid[r][c] = '.';
        LB b; LEVELS[i].build(b);
        int p = 0, g = 0;
        for (int r = 0; r < LH; r++) for (int c = 0; c < LWc; c++) { if (grid[r][c] == 'P') p++; if (grid[r][c] == 'G') g++; }
        if (p != 1 || g != 1) { fprintf(f, "Nivel %d: P=%d G=%d\n", i + 1, p, g); errors++; }
        fprintf(f, "Nivel %2d %-16s ancho %3d  sierras %2zu  laseres %zu\n", i + 1, LEVELS[i].name, LWc, saws.size(), lasers.size());
    }
    fprintf(f, errors ? "ERRORES: %d\n" : "OK\n", errors);
    fclose(f);
    return errors;
}
static void prepShot(int lv) {
    loadLevel(lv);
    gtime = 1.3f; levelTime = 0.6f; updateSaws(levelTime); bannerT = 0;
    for (int k = 0; k < 40; k++) updateChains(pl.x + PW / 2, pl.y + PH, 1, 1, 1, 0);
    shx = shy = 0;
}
static void mapLevel(int lv, const char* out) {
    prepShot(lv);
    int W = (int)(LWc * TS * SC);
    std::vector<uint32_t> big((size_t)W * SH);
    for (float cx = 0;; cx += VW) {
        camX = std::min(cx, LWc * TS - VW);
        drawWorld(false, false);
        int base = (int)(camX * SC);
        for (int y = 0; y < SH; y++) for (int x = 0; x < SW && base + x < W; x++) big[(size_t)y * W + base + x] = FB[(size_t)y * SW + x];
        if (camX + VW >= LWc * TS) break;
    }
    writeBMP(out, big.data(), W, SH);
}
static void shotLevel(int lv, float cam, const char* out) {
    prepShot(lv);
    camX = clampf(cam, 0, LWc * TS - VW);
    drawGame();
    writeBMP(out, FB, SW, SH);
}

// --- bot comprobador: busca una secuencia de controles que supere el nivel con la fisica real ---
static int rootAct = 1;
static bool searchFrom(size_t& nodesOut, bool dynamic) {
    std::vector<std::pair<int, int>> cc;
    for (int r = 0; r < LH; r++) for (int c = 0; c < LWc; c++) if (grid[r][c] == 'C' || grid[r][c] == 'D') cc.push_back({ r, c });
    size_t nc = cc.size();
    std::vector<Player> P; std::vector<float> LT; std::vector<int> PAR; std::vector<uint8_t> ACT;
    std::vector<uint8_t> CS; std::vector<float> CT;
    const size_t MAXN = 1200000;
    auto push = [&](int parent, int act) {
        P.push_back(pl); LT.push_back(levelTime); PAR.push_back(parent); ACT.push_back((uint8_t)act);
        for (auto& q : cc) { CS.push_back((uint8_t)crumbleS[q.first][q.second]); CT.push_back(crumbleT[q.first][q.second]); }
        return (int)P.size() - 1;
    };
    auto restore = [&](int i) {
        pl = P[i]; levelTime = LT[i];
        for (size_t k = 0; k < nc; k++) { crumbleS[cc[k].first][cc[k].second] = CS[i * nc + k]; crumbleT[cc[k].first][cc[k].second] = CT[i * nc + k]; }
        state = ST_PLAY;
    };
    std::unordered_set<uint64_t> seen;
    std::priority_queue<std::pair<float, int>> pq;
    float t0 = levelTime;
    int nAct = botDash ? 8 : 6;
    pq.push({ 0.f, push(-1, rootAct) });
    while (!pq.empty() && P.size() < MAXN) {
        int i = pq.top().second; pq.pop();
        for (int act = 0; act < nAct; act++) {
            restore(i);
            int dir = act % 3 - 1; bool jh = act >= 3 && act < 6, prevJ = ACT[i] >= 3 && ACT[i] < 6;
            if (act >= 6) dir = act == 6 ? -1 : 1;
            memset(kd, 0, sizeof(kd));
            kd[VK_LEFT] = dir < 0; kd[VK_RIGHT] = dir > 0; kd[VK_SPACE] = jh;
            if (jh && !prevJ) pl.jbuf = JBUF;
            if (act >= 6) { if (!pl.canDash) continue; pl.dbuf = 0.1f; }
            for (int k = 0; k < 6 && state == ST_PLAY; k++) {
                levelTime += DT; updateSaws(levelTime); updateCrumbles(DT); playerStep(DT);
            }
            if (state == ST_DEAD) continue;
            if (state == ST_WIN) { nodesOut = P.size(); rootAct = act; state = ST_PLAY; return true; }
            if (levelTime - t0 > 45.f) continue;
            uint64_t key = (uint64_t)(int)(pl.x / 3) | ((uint64_t)(int)(pl.y / 3) << 11) |
                           ((uint64_t)(int)lroundf(pl.vx / 40 + 8) << 18) | ((uint64_t)(int)lroundf(pl.vy / 50 + 20) << 23) |
                           ((uint64_t)(pl.ground ? 1 : 0) << 29) | ((uint64_t)(pl.wall + 1) << 30) | ((uint64_t)(pl.jumping ? 1 : 0) << 32) |
                           ((uint64_t)(jh ? 1 : 0) << 33);
            uint64_t h2 = 1469598103934665603ULL;
            if (dynamic) h2 = (h2 ^ (uint64_t)(int)(levelTime / 0.1f)) * 1099511628211ULL;
            h2 = (h2 ^ (uint64_t)((pl.canDash ? 1 : 0) + (pl.dashT > 0 ? 2 : 0))) * 1099511628211ULL;
            for (auto& q : cc) { h2 = (h2 ^ (uint64_t)(crumbleS[q.first][q.second] * 64 + (int)(crumbleT[q.first][q.second] * 20))) * 1099511628211ULL; }
            key ^= h2 << 34 | h2 >> 30;
            if (!seen.insert(key).second) continue;
            int j = push(i, act);
            float dx = pl.x - goalX, dy = pl.y - goalY;
            pq.push({ -(sqrtf(dx * dx + dy * dy) + (levelTime - t0) * 40.f), j });
        }
    }
    nodesOut = P.size();
    return false;
}
static bool levelDynamic() {
    bool dynamic = !lasers.empty() || !turrets.empty() || !drips.empty();
    for (const Saw& s : saws) if (s.type != SAW_FIXED) dynamic = true;
    return dynamic;
}
static std::vector<std::pair<int, int>> parseHint(const char* wps) {
    std::vector<std::pair<int, int>> v;
    for (const char* p = wps; p && *p;) {
        int c, r, n = 0;
        if (sscanf(p, "%d,%d%n", &c, &r, &n) != 2) break;
        v.push_back({ c, r });
        p += n; while (*p == ';') p++;
    }
    return v;
}
static int solveLevel(int lv, FILE* out, const char* wpsOverride) {
    simMode = true;
    loadLevel(lv);
    rootAct = 1;
    bool dynamic = levelDynamic();
    const char* wps = (wpsOverride && *wpsOverride) ? wpsOverride : LEVELS[lv].hint;
    std::vector<std::pair<float, float>> targets;
    for (auto& w : parseHint(wps)) targets.push_back({ w.first * TS + 8.f, (w.second + 1) * (float)TS });
    targets.push_back({ goalX, goalY });
    size_t total = 0;
    for (size_t k = 0; k < targets.size(); k++) {
        goalX = targets[k].first; goalY = targets[k].second;
        size_t n = 0;
        bool ok = searchFrom(n, dynamic);
        total += n;
        if (!ok) {
            fprintf(out, "Nivel %2d %-16s SIN SOLUCION en el tramo %zu de %zu hacia (%d,%d)  nodos %zu\n", lv + 1, LEVELS[lv].name,
                    k + 1, targets.size(), (int)(goalX / TS), (int)(goalY / TS) - 1, total);
            simMode = false;
            return 0;
        }
    }
    fprintf(out, "Nivel %2d %-16s RESUELTO  tiempo bot %.2fs  tramos %zu  nodos %zu\n", lv + 1, LEVELS[lv].name, levelTime, targets.size(), total);
    simMode = false;
    return 1;
}
// comprueba que cada fragmento de luz se puede alcanzar (el bot puede usar el dash)
static int fragLevel(int lv, FILE* out) {
    simMode = true; botDash = true;
    loadLevel(lv);
    std::vector<Frag> fs = frags;
    bool dynamic = levelDynamic();
    int okAll = 1;
    for (size_t k = 0; k < fs.size(); k++) {
        loadLevel(lv); rootAct = 1;
        int fc = (int)(fs[k].x / TS);
        std::vector<std::pair<float, float>> targets;
        for (auto& w : parseHint(LEVELS[lv].hint)) { if (w.first >= fc - 1) break; targets.push_back({ w.first * TS + 8.f, (w.second + 1) * (float)TS }); }
        targets.push_back({ fs[k].x, fs[k].y + 7.f });
        bool ok = false; size_t total = 0;
        for (int mode = 0; mode < 2 && !ok; mode++) {      // primero sin dash, luego con dash
            botDash = mode == 1; loadLevel(lv); rootAct = 1; ok = true;
            for (size_t q = 0; q < targets.size() && ok; q++) {
                goalX = targets[q].first; goalY = targets[q].second;
                simTouch = q + 1 == targets.size();
                size_t n = 0; ok = searchFrom(n, dynamic); total += n;
            }
        }
        simTouch = false;
        fprintf(out, "Nivel %2d fragmento %zu (%d,%d): %s  nodos %zu\n", lv + 1, k + 1, fc, (int)(fs[k].y / TS), ok ? "alcanzable" : "NO ALCANZADO", total);
        if (!ok) okAll = 0;
    }
    botDash = false; simMode = false;
    return okAll;
}

int WINAPI WinMain(HINSTANCE inst, HINSTANCE, LPSTR cmd, int) {
    SetProcessDPIAware();
    srand(GetTickCount());
    initFramebuffer();
    genPalettes();
    for (int i = 0; i < 90; i++) amb[i] = { frand() * SW, frand() * SH, 0.6f + frand() * 0.8f, frand() * 6.28f };
    loadProgress();

    if (cmd && strstr(cmd, "--check")) {
        char out[MAX_PATH] = "check.txt"; sscanf(strstr(cmd, "--check") + 7, "%259s", out);
        return checkLevels(out);
    }
    if (cmd && strstr(cmd, "--frag")) {
        int lv = 0; char out[MAX_PATH] = "frag.txt";
        sscanf(strstr(cmd, "--frag") + 6, "%d %259s", &lv, out);
        FILE* f = fopen(out, "w"); if (!f) return 2;
        int ok = fragLevel(std::max(1, std::min(lv, NL)) - 1, f);
        fclose(f);
        return ok ? 0 : 1;
    }
    if (cmd && strstr(cmd, "--solve")) {
        int lv = 0; char out[MAX_PATH] = "solve.txt", wps[1024] = "";
        sscanf(strstr(cmd, "--solve") + 7, "%d %259s %1023s", &lv, out, wps);
        FILE* f = fopen(out, "w"); if (!f) return 2;
        int ok = solveLevel(std::max(1, std::min(lv, NL)) - 1, f, wps);
        fclose(f);
        return ok ? 0 : 1;
    }
    if (cmd && strstr(cmd, "--map")) {
        int lv = 1; char out[MAX_PATH] = "map.bmp";
        sscanf(strstr(cmd, "--map") + 5, "%d %259s", &lv, out);
        mapLevel(std::max(1, std::min(lv, NL)) - 1, out);
        return 0;
    }
    if (cmd && strstr(cmd, "--bench")) {
        int lv = 1; char out[MAX_PATH] = "bench.txt";
        sscanf(strstr(cmd, "--bench") + 7, "%d %259s", &lv, out);
        prepShot(std::max(1, std::min(lv, NL)) - 1);
        LARGE_INTEGER f0, a, b; QueryPerformanceFrequency(&f0); QueryPerformanceCounter(&a);
        for (int k = 0; k < 120; k++) { camX = clampf(k * 4.f, 0, LWc * TS - VW); gtime += 0.016f; drawGame(); }
        QueryPerformanceCounter(&b);
        FILE* f = fopen(out, "w"); if (f) { fprintf(f, "nivel %d: %.2f ms por fotograma\n", lv, (b.QuadPart - a.QuadPart) * 1000.0 / f0.QuadPart / 120); fclose(f); }
        return 0;
    }
    if (cmd && (strstr(cmd, "--winshot") || strstr(cmd, "--comboshot"))) {   // capturas de la puntuacion
        bool win_ = strstr(cmd, "--winshot") != nullptr; noSave = true;
        int lv = 1; char out[MAX_PATH] = "win.bmp";
        sscanf(strstr(cmd, win_ ? "--winshot" : "--comboshot") + (win_ ? 9 : 11), "%d %259s", &lv, out);
        lv = std::max(1, std::min(lv, NL)) - 1;
        prepShot(lv);
        pl.x = goalX - 80; pl.y = goalY - PH - 40; pl.vy = -100; pl.ground = false; updateCamera(0, true);
        comboN = 0; comboPulse = 0;
        addCombo("Pared", 25); addCombo("Dash", 20); addCombo("Pared", 25); addCombo("Luz", 150);
        for (Popup& q : popups) { q.life -= 0.15f; q.y -= 6; }
        if (win_) {
            frags[0].got = frags[1].got = true; fragsRun = 2; levelTime = GOLD_T[lv] - 1.2f; deathsLevel = 3;
            win(); winT = 1.3f; winShown = 3; state = ST_WIN; gtime = 1.05f;
        }
        drawGame();
        writeBMP(out, FB, SW, SH);
        return 0;
    }
    if (cmd && strstr(cmd, "--shot")) {
        int lv = 1; float cam = 0; char out[MAX_PATH] = "shot.bmp";
        sscanf(strstr(cmd, "--shot") + 6, "%d %f %259s", &lv, &cam, out);
        shotLevel(std::max(1, std::min(lv, NL)) - 1, cam, out);
        return 0;
    }
    if (cmd && (strstr(cmd, "--title") || strstr(cmd, "--end"))) {
        bool end = strstr(cmd, "--end") != nullptr;
        char out[MAX_PATH] = "title.bmp"; sscanf(strstr(cmd, end ? "--end" : "--title") + (end ? 5 : 7), "%259s", out);
        gtime = 1.f; sel = 2; bestMs[0] = 9320; bestMs[1] = 15840;
        for (int k = 0; k < 40; k++) updateChains(260, 298, 1, 1, 1, 200);
        if (end) drawEnd(); else drawTitle();
        writeBMP(out, FB, SW, SH);
        return 0;
    }

    timeBeginPeriod(1);
    HMODULE xi = LoadLibraryA("xinput1_4.dll");
    if (!xi) xi = LoadLibraryA("xinput9_1_0.dll");
    if (xi) xget = (XInputGetStateFn)GetProcAddress(xi, "XInputGetState");
    audioInit();

    WNDCLASSA wc = {};
    wc.style = CS_HREDRAW | CS_VREDRAW; wc.lpfnWndProc = WndProc; wc.hInstance = inst;
    wc.hCursor = LoadCursor(nullptr, IDC_ARROW); wc.lpszClassName = "AkariDash";
    wc.hIcon = LoadIcon(nullptr, IDI_APPLICATION);
    RegisterClassA(&wc);
    RECT wa; SystemParametersInfoA(SPI_GETWORKAREA, 0, &wa, 0);
    float wsc = std::min(1.f, std::min((wa.right - wa.left) * 0.92f / SW, (wa.bottom - wa.top) * 0.86f / SH));
    RECT r = { 0, 0, (LONG)(SW * wsc), (LONG)(SH * wsc) };
    AdjustWindowRect(&r, WS_OVERLAPPEDWINDOW, FALSE);
    hwnd = CreateWindowExA(0, "AkariDash", "Akari Dash", WS_OVERLAPPEDWINDOW | WS_VISIBLE, CW_USEDEFAULT, CW_USEDEFAULT,
                           r.right - r.left, r.bottom - r.top, nullptr, nullptr, inst, nullptr);

    LARGE_INTEGER freq, last, now; QueryPerformanceFrequency(&freq); QueryPerformanceCounter(&last);
    while (running) {
        MSG msg;
        while (PeekMessageA(&msg, nullptr, 0, 0, PM_REMOVE)) {
            if (msg.message == WM_QUIT) running = false;
            TranslateMessage(&msg); DispatchMessageA(&msg);
        }
        QueryPerformanceCounter(&now);
        float dt = (float)(now.QuadPart - last.QuadPart) / freq.QuadPart; last = now;
        if (dt > 0.1f) dt = 0.1f;
        frameUpdate(dt);
        frameDraw();
        HDC dc = GetDC(hwnd); present(dc); ReleaseDC(hwnd, dc);
        Sleep(1);
    }
    audioShutdown();
    timeEndPeriod(1);
    DestroyWindow(hwnd);
    return 0;
}
