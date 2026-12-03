@echo off
setlocal
cd /d "%~dp0"

where pythonw.exe >nul 2>nul
if not errorlevel 1 (
    start "" pythonw.exe "RocoCoverTool.py"
    exit /b 0
)

where python.exe >nul 2>nul
if not errorlevel 1 (
    python.exe "RocoCoverTool.py"
    exit /b 0
)

echo Python not found. Please install Python 3.10+ first.
pause
