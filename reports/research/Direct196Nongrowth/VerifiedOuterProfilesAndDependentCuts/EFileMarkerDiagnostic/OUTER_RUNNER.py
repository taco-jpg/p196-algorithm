import pathlib,subprocess,resource,time,json
root=pathlib.Path("/workspace/scratch/p196-root370-E-prefix-growing-native-v107/attempt3-file-markers")
u0=resource.getrusage(resource.RUSAGE_CHILDREN)
t=time.monotonic()
p=subprocess.run(['python3',str(root/'RUN.py'),str(root),'run'],check=False)
u1=resource.getrusage(resource.RUSAGE_CHILDREN)
report={'schema':'p196-native-family-resource-v1','elapsed_seconds':time.monotonic()-t,'family_user_seconds':u1.ru_utime-u0.ru_utime,'family_system_seconds':u1.ru_stime-u0.ru_stime,'family_peak_rss_KiB':u1.ru_maxrss,'driver_exit_code':p.returncode,'qualification':'Waited native driver process family, not an isolated per-proof CPU measurement.'}
(root/'OUTER_FAMILY_USAGE.json').write_text(json.dumps(report,indent=2)+'\n')
print(json.dumps(report))
raise SystemExit(p.returncode)
