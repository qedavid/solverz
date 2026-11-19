import core, time
for Uq in [(3,3,3,3,3),(3,3,3,9),(3,3,27),(3,9,9),(9,27),(3,81),(243,)]:
    t0 = time.time(); print(Uq, 'z=4', sorted(core.achievable(Uq, 4)), round(time.time() - t0), 's', flush=True)
