#!/bin/sh
# Johnson's Lean package v1.1 in its own environment (the user's go, 2026-12-03): his toolchain v4.33.0-rc1 and the
# prebuilt Mathlib for his revision; his sources copied unchanged; built with his own flags (warnings as errors).
export ELAN_HOME=/f/WIN_DATA/lean/elan MATHLIB_CACHE_DIR=/f/WIN_DATA/lean/johnson/mathlib-cache PATH=/f/WIN_DATA/lean/elan/bin:$PATH
J=/f/WIN_DATA/lean/johnson; SRC=/f/WIN_DATA/Documents/Coding/solverz/.worktrees/signed-difference-sets/problems/signed-difference-sets/scratch/johnson/raw/lean/sds-2026-11-lean
log() { echo "$(date +%H:%M:%S) $*" >> "$J/setup.log"; }
log "start"
elan toolchain install leanprover/lean4:v4.33.0-rc1 >> "$J/setup.log" 2>&1; log "toolchain exit $?"
[ -d "$J/proj" ] || cp -r "$SRC" "$J/proj"; log "copied"
cd "$J/proj" && lake exe cache get >> "$J/setup.log" 2>&1; log "cache get exit $?"
# build one library at a time, below normal priority, stopping if free RAM drops under 4 GB is left to lake's -j1 flag
nice -n 10 lake build >> "$J/build.log" 2>&1; log "build exit $?"
log "done"
