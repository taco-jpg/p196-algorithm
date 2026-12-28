import hashlib, re

def fingerprint(text):
 b=text.encode()
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}


def declaration(text,name):
 start=text.index('theorem '+name+'\n');begin=start+len('theorem '+name)
 depth=0;colon=None
 for at in range(begin,len(text)):
  char=text[at]
  if char in '([{':depth+=1
  elif char in ')]}':depth-=1
  elif char==':' and depth==0:colon=at;break
 assert colon is not None
 proof=text.index(' := by',colon);telescope=text[begin:colon]
 args=[];depth=0;group=None
 for at,char in enumerate(telescope):
  if char=='(':
   if depth==0:group=at+1
   depth+=1
  elif char==')':depth-=1
  elif char==':' and depth==1 and group is not None:
   args.extend(telescope[group:at].strip().split());group=None
 return {'start':start,'colon':colon,'proof':proof,'telescope':telescope,'conclusion':text[colon+1:proof].strip(),'args':args}


def literal(text):
 def matched(m):
  index,base=m.group(1),m.group(2)
  return '(A '+index+' = '+base+' + 9 * carry A (V - '+index+') ∧ carry A ('+index+' + 1) = carry A (V - '+index+'))'
 text=re.sub(r'\bMatched A V (\([^()]+\)|[A-Za-z0-9_]+) ([A-Za-z0-9_]+)',matched,text)
 for name,low,high in [('LowerMismatch','1','0'),('UpperMismatch','0','1')]:
  def mismatch(m):
   index=m.group(1)
   return '(A '+index+' = 9 ∧ carry A ('+index+' + 1) = '+low+' ∧ carry A (V - '+index+') = '+high+')'
  text=re.sub(r'\b'+name+r' A V (\([^()]+\)|[A-Za-z0-9_]+)',mismatch,text)
 assert not re.search(r'\b(?:Matched|LowerMismatch|UpperMismatch)\b',text)
 return text


