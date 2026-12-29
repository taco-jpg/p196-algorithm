from pathlib import Path
import re, string
mods=[]
def split(mod,block):
 p=Path(mod+'.lean');src=p.read_text()
 Path(mod+'.monolithic.txt').write_text(src)
 head=src[:src.index('theorem ')]
 end='end '+re.search(r'^namespace (\S+)',src,re.M).group(1)+'\n'
 raw=src[src.index('theorem '):src.rindex('end ')]
 units=['theorem '+x for x in raw.split('theorem ')[1:]]
 prev=re.search(r'^import (\S+)',head,re.M).group(1)
 names=[]
 for j,i in enumerate(range(0,len(units),block)):
  name=mod if i+block>=len(units) else mod+string.ascii_uppercase[j]
  Path(name+'.lean').write_text(re.sub(r'^import \S+', 'import '+prev,head,count=1,flags=re.M)+''.join(units[i:i+block])+end)
  names.append(name);prev=name
 return names
for m in ['CofinalNodeChecks2','CofinalNodeChecks3','CofinalNodeChecks4']:
 mods.extend(split(m,3))
mods+=['CofinalNodeExact','CofinalRankData']
for m in ['CofinalRankChecks1','CofinalRankChecks2','CofinalRankChecks3']:
 mods.extend(split(m,2))
mods+=['CofinalRankChecks4','CofinalRankChecks5','CofinalRankChecks6','CofinalRankChecks7','CofinalRankExact','PrefixCloneObstruction']
s=Path('verify-prefix-split.py').read_text()
s=re.sub(r'mods=\[.*\]',f'mods={mods!r}',s,count=1)
Path('verify-prefix-split-resume2.py').write_text(s)
print('remaining modules',mods)
