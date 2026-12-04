#!/bin/sh
# complete-lists control again with the final binary, both join modes (after the theorem-free retry frees a thread)
cd "$(dirname "$0")"
until grep -q "finished" ../sample/after_nothm.log 2>/dev/null; do sleep 15; done
python complete_lists2.py ../ind/ind12.exe > complete_lists_ind12.out 2>&1
python complete_lists2.py ../ind/ind12.exe --levels > complete_lists_ind12_levels.out 2>&1
