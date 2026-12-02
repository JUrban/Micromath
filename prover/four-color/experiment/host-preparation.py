"""Optional compiled host loops; Python implementations remain the reference."""
import importlib.util
import os
from pathlib import Path
import sys

BINARY = Path(__file__).resolve().parents[3] / 'build/four-color/host-preparation.so'


def load():
    if os.getenv('UM4CT_PYTHON_HOST_PREPARE') or not BINARY.is_file():return None
    name = '_um_four_color_host'
    if name not in sys.modules:
        spec = importlib.util.spec_from_file_location(name,BINARY)
        module = importlib.util.module_from_spec(spec)
        spec.loader.exec_module(module)
        sys.modules[name] = module
    return sys.modules[name]
