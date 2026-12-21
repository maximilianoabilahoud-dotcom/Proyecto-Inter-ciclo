# Akari Dash

Plataformas de precisión en 2D hecho **enteramente en C++** con la API de Windows (Win32 + GDI + waveOut + XInput), sin librerías externas.

Akari, una chica de estilo anime con coletas rosas y bufanda roja, cruza un bosque de bambú y una ciudad de neón para rescatar a su gato Kuro. Muertes instantáneas, reintento inmediato y niveles difíciles.

**Edición navideña:** nieve, gorros de Papá Noel, guirnaldas de luces y un árbol junto a Kuro. Se activa y desactiva con la tecla `N`.

## Características

- 10 niveles en 2 mundos: *Bosque de bambú* y *Ciudad de neón*.
- Salto variable, salto en pared, deslizamiento por pared, tiempo coyote, salto anticipado y dash horizontal recargable.
- Obstáculos: pinchos, sierras fijas, móviles y en órbita, láseres, bloques que se desmoronan, muelles, torretas y estalactitas.
- 3 fragmentos de luz por nivel, medallas de bronce, plata y oro, y nivel perfecto.
- Combos en el aire, puntos por nivel y récord guardado en `highscore.txt`.
- Gráficos suavizados a 1280×720 con contorno de tinta, paralaje, niebla y partículas.
- Música chiptune y efectos de sonido generados por código.
- Compatible con mando de Xbox.

## Controles

| Acción | Teclado | Mando |
|---|---|---|
| Moverse | ← → / A D | Cruceta / stick |
| Saltar (mantener = más alto) | Espacio, Z, W, ↑ | A |
| Dash | X, C, J, L, Shift | RB, LB, gatillo derecho |
| Reiniciar nivel | R | Y / Back |
| Pausa | Esc | Start |
| Música | M | |
| Modo navidad | N | |
| Pantalla completa | F11 | |

## Compilar

Necesitas Visual Studio Build Tools con la carga de trabajo de C++ (MSVC). Desde la carpeta del proyecto:

```bat
build.bat
```

Genera `AkariDash.exe`.

## Herramientas de prueba

El ejecutable incluye modos por línea de comandos para comprobar los niveles:

- `--check salida.txt` valida la estructura de todos los niveles.
- `--solve N salida.txt` hace que un bot busque una ruta que supere el nivel N con la física real.
- `--frag N salida.txt` comprueba que los fragmentos del nivel N se pueden alcanzar.
- `--shot N camX salida.bmp`, `--map N salida.bmp`, `--title salida.bmp` generan capturas.
- `--bench N salida.txt` mide el tiempo de dibujo por fotograma.
