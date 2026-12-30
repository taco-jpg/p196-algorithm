"""Set up an isolated read-only import view for the Physical module."""
import pathlib,hashlib,runpy
P=pathlib.Path
root=P.cwd()
base=root.parents[3]
runpy.run_path('provider.py')
def bind(t,p):
 if not t.exists(): t.symlink_to(p,target_is_directory=p.is_dir())
 assert t.resolve()==p.resolve()
q=root/'.combined/P196'
(q/'Direct196Overflow').mkdir(parents=True,exist_ok=True)
for s in ['TemporalCarry','Foundations']:bind(q/s,root/'P196'/s)
p=base/'decimal-binary-core/.binary/P196/Direct196Overflow'
pins={
'CarryPartition':'2b7e33dc2cb2161ffb78927914325275522ee6bd2908d46a08a092a4a984e8a3',
'StrideCounts':'afc01c06cf8ef46fe5cfc91b48e496249fe320e84efc5e90b2316349f8e92d4e',
'CanonicalGap':'8d243c4910b92c459336207fe5e885a5c378503ebd4891d80e8370da9cb67cc4',
'BinaryMask':'2d75fb17025fed4e37406cc06a934b7cc271b7ed79b37b1cdc6c6e46f5bc48bb',
'BinaryFrontier':'08ea1c6125a10bfbeb27730b299971ba095a9d3f6cdcc7c6e35c1b771a25ec52',
'BinaryOrbit':'120074df1baab2726998ab2bd154fb577fe918a49c42f4a1df1df6431d97720f',
'BinaryCode':'85a749bad581970f00181b101736edea1bfb186353da9838c54bc489f7cf96c4'}
for n,h in pins.items():
 f=p/(n+'.olean')
 assert hashlib.sha256(f.read_bytes()).hexdigest()==h,f
 bind(q/'Direct196Overflow'/f.name,f)
 print(n,h)
bind(q/'Direct196Overflow/MaskPopulation.olean',root/'P196/Direct196Overflow/MaskPopulation.olean')
