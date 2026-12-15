#!/usr/bin/env bash
set -euo pipefail
cd "$(dirname "$0")/.."
mkdir -p build-pdf
cd paper
latexmk -pdf -halt-on-error -interaction=nonstopmode -outdir=../build-pdf main.tex
