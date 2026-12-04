import sys, gen
rids = sys.argv[1].split(","); out = sys.argv[2]
maxord = int(sys.argv[3]) if len(sys.argv) > 3 else 120
print("jobs", gen.write_jobs(rids, out, maxord))
