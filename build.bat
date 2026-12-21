@echo off
rem Compila Akari Dash con el compilador de Visual Studio (MSVC).
setlocal
cd /d "%~dp0"
set "VSWHERE=%ProgramFiles(x86)%\Microsoft Visual Studio\Installer\vswhere.exe"
if not exist "%VSWHERE%" (
  echo No se encuentra Visual Studio Build Tools.
  exit /b 1
)
for /f "usebackq tokens=*" %%i in (`"%VSWHERE%" -latest -products * -requires Microsoft.VisualStudio.Component.VC.Tools.x86.x64 -property installationPath`) do set "VSDIR=%%i"
if not defined VSDIR (
  echo Falta el componente de C++ de Visual Studio.
  exit /b 1
)
call "%VSDIR%\VC\Auxiliary\Build\vcvars64.bat" >nul
cl /nologo /O2 /EHsc /utf-8 /std:c++17 /W3 /D_CRT_SECURE_NO_WARNINGS main.cpp /Fe:AkariDash.exe /link /SUBSYSTEM:WINDOWS
if errorlevel 1 exit /b 1
del /q main.obj 2>nul
echo.
echo Listo: AkariDash.exe
