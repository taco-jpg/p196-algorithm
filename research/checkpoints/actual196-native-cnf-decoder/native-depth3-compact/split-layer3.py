from pathlib import Path
s=Path('Head12Layer3.monolithic.txt').read_text()
header=s[:s.index('def rows3Data')]
content=s[s.index('def rows3Data'):s.index('#print axioms')]
names=[r.split()[-1] for r in s.splitlines() if r.startswith('#print axioms ')]
ns='Agent104.DFASafety.NativeCNF.Reverse.Renewal.Preimage.Head12Data'
cuts=[content.index('theorem exact3_chunk60'),content.index('def minTr3'),content.index('theorem map3_final_chunk0')]
pieces=[content[:cuts[0]],content[cuts[0]:cuts[1]],content[cuts[1]:cuts[2]],content[cuts[2]:]]
mods=['Head12Layer3RowData','Head12Layer3Rows','Head12Layer3MapData','Head12Layer3']
imports=['Head12Layer2']+mods[:-1]
for mod,dep,part in zip(mods,imports,pieces):
 p=header.replace('import Head12Layer2','import '+dep)+part
 p+=''.join('#print axioms '+name+'\n' for name in names if ('theorem '+name+' ') in part or ('theorem '+name+'\n') in part or ('theorem '+name+':') in part)
 p+='end '+ns+'\n';Path(mod+'.lean').write_text(p)
