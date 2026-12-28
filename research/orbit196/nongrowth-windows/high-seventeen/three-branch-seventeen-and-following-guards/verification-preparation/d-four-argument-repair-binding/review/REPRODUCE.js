async function reproduce(fetchRaw){
 const e={"checker":{"bytes":14019,"sha256":"5917c9200be272dbca5c49c384953953ee168b4b36aa1d97880ca84221427629","git_blob":"a386376de1aa1cc78c7996d7c45a8a882fac216a","created":true,"whole_readback":true},"input":{"bytes":456160,"sha256":"deb9670ad15a544d6c2a431180e78dfef02ac19e19a8d59601be6fcff3e58b32","git_blob":"5924cd4d6c1d411c4807d050940649ea441f2059","created":true,"whole_readback":true},"report":{"bytes":16475,"sha256":"531bd34c49185e45d6a6218b612e643f43f2a7fac6243d0d8cf554ea4124b89e","git_blob":"5689248a98e9fc8a805f929938e8fc446f7fa6bf","created":true,"whole_readback":true}},c=await fetchRaw(e.checker.git_blob),a=new Function(c+"\nreturn{U,bindD72};")();
 function exact(raw,p){const q=a.U.pin(raw);for(const k of["git_blob","bytes","sha256"])if(q[k]!==p[k])throw Error("Identity "+k);}
 exact(c,e.checker);const i=await fetchRaw(e.input.git_blob),r=await fetchRaw(e.report.git_blob);exact(i,e.input);exact(r,e.report);
 const out=JSON.stringify(a.bindD72(JSON.parse(i)),null,2)+"\n";if(out!==r)throw Error("Complete binding report mismatch");
 return JSON.parse(out);
}
