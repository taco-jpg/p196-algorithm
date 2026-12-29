"""Bind checked source and object inputs for the 196 specialization."""
import hashlib, pathlib
P=pathlib.Path
p=P.cwd().parents[3]/'decimal-population/.pop/P196/Direct196Overflow'
pins={
'MaskPopulation.lean':'566a3751d2ffa65c3927179b11658d7d8da441d7d8a9ed32b8cdb659a04f9f84',
'MaskPopulation.olean':'5f24e6b814c03f20c801569a741fdcd1d685858c4fd947d3afac72973d61fe26',
'StrideCounts.lean':'df988acc6512e55251564593ea65f7e00cceeb9e29abe3896812c08c04b6c572',
'StrideCounts.olean':'afc01c06cf8ef46fe5cfc91b48e496249fe320e84efc5e90b2316349f8e92d4e',
'CarryPartition.lean':'678663e5897ed509149adfd660d3e50e2652913cbc8bcd6cff491b83eef506e7',
'CarryPartition.olean':'2b7e33dc2cb2161ffb78927914325275522ee6bd2908d46a08a092a4a984e8a3'}
for f,h in pins.items():
 assert hashlib.sha256((p/f).read_bytes()).hexdigest()==h,f
 print(h,f)
target=P('P196/Direct196Overflow')
if not target.exists():target.symlink_to(p,target_is_directory=True)
assert target.resolve()==p.resolve()
