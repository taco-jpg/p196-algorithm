import argparse,base64,binascii,gzip,hashlib,json,pathlib
def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob_sha1':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest(),'mode':'100644'}
p=argparse.ArgumentParser();p.add_argument('packet',type=pathlib.Path);p.add_argument('--output',type=pathlib.Path);a=p.parse_args()
m=json.loads((a.packet/'OBJECT_ENCODING.json').read_text());texts=[]
for part in m['parts']:
 b=(a.packet/part['file']).read_bytes();assert pin(b)=={k:part[k] for k in ['bytes','sha256','git_blob_sha1','mode']};texts.append(b.decode().strip())
encoded=''.join(texts);assert len(encoded)==m['base64_characters']
gz=base64.b64decode(encoded,validate=True);assert pin(gz)==m['gzip']
obj=gzip.decompress(gz);assert pin(obj)==m['object'];assert format(binascii.crc32(obj)&0xffffffff,'08x')==m['crc32']
if a.output:
 with a.output.open('xb') as f:f.write(obj)
print(json.dumps({'status':'PASS_SAVED_OBJECT_RECONSTRUCTION','object':m['object'],'native_execution':False,'written':str(a.output) if a.output else None}))
