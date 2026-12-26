#!/usr/bin/env python3
"""Replay the immutable original-data review. Never invokes proof programs."""
import base64,gzip,hashlib,json,sys
from pathlib import Path

def pin(b):
 return {'bytes':len(b),'sha256':hashlib.sha256(b).hexdigest(),'git_blob':hashlib.sha1(b'blob '+str(len(b)).encode()+b'\0'+b).hexdigest()}

def guard(event,args):
 if event in {'subprocess.Popen','os.system','os.posix_spawn','socket.__new__','socket.connect','socket.getaddrinfo'}:raise RuntimeError('Data-only reproduction blocks '+event)

def main():
 sys.addaudithook(guard)
 directory=Path(sys.argv[1]);checker=(directory/'review_original.py').read_bytes()
 assert pin(checker)=={'bytes': 28346, 'sha256': 'd4e79199fb6ee27a0aa1196f83cfbf950dd1ef847eaaf3114cf32036f3cd3931', 'git_blob': '33cf3e88120ae58b708062cb11631d66c6e86644'}
 parts=[directory/('ORIGINAL_INPUTS.part%02d.b64'%i) for i in range(1,4)]
 encoded=b''.join(p.read_bytes() for p in parts) if all(p.exists() for p in parts) else (directory/'ORIGINAL_INPUTS.json.gz.b64').read_bytes()
 assert pin(encoded)=={'bytes':2308672,'sha256':'33a861d4f6402dd53cb4f45d708e808db4dc330202f5392a9e136f10894e0336','git_blob':'471cb4dc3f8dc70992f9bbdd4e637c766b3f21c2'}
 raw=gzip.decompress(base64.b64decode(encoded,validate=True))
 assert pin(raw)=={'bytes':13066508,'sha256':'858ad12e6b808f485cdc67ce624f69f6d0624daa4dc0ee56edb623939716c05e','git_blob':'40b82a4d36f771d86cb5f7d8316bc705a6b6a8d1'}
 namespace={'__name__':'independent_original_review_replay'};exec(compile(checker,'review_original.py','exec'),namespace)
 report=namespace['review'](raw);body=namespace['dumps'](report)
 assert pin(body)=={'bytes': 873451, 'sha256': '9aced650972f713f9d1659ec15c41d279d7b333ddb20e0c8ed1be1574bcd7dfc', 'git_blob': '3e786c17c0f3f6e99a104d9f6d48f837bde2b121'}
 if (directory/'REVIEW.json').exists():assert body==(directory/'REVIEW.json').read_bytes()
 (directory/'REPLAY_REPORT.json').write_bytes(body)
 result={'status':'WHOLE_ORIGINAL_PREFIX5_REVIEW_REPRODUCED_EXACTLY','checks':report['check_count'],'findings':report['finding_count'],'report':pin(body),'new_native_processes':0,'provider_original_requests':0}
 (directory/'REPLAY_RESULT.json').write_text(json.dumps(result,ensure_ascii=False,indent=2)+'\n')
 print(json.dumps(result,sort_keys=True))

if __name__=='__main__':main()
