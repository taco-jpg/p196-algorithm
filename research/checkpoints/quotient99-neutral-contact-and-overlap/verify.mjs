import fs from 'node:fs';
import assert from 'node:assert/strict';
const get=f=>JSON.parse(fs.readFileSync(new URL(f,import.meta.url),'utf8'));
for(let name of ['neutral','pair-birth','overlap']){
 const p=get('./'+name+'.json');
 let got;
 if(name==='neutral')got=eval(p.verify+'\ntest()');
 else if(name==='pair-birth'){let packet=p.p;got=eval(p.verify+'\ntest(packet)');}
 else{let contacts=p.contacts;got=eval(p.verify+'\ntest(contacts)');}
 assert.deepEqual(got,p.receipt);
 console.log(name,'PASS',name==='overlap'?{contacts:got.contact.length,random:got.random}:got);
}
