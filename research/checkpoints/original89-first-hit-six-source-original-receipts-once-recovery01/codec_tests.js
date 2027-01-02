function testReceiptFixedCodec(factory, hashes) {
 const C=factory(),H=hashes(),checks=[],vectors=[];
 const eq=(a,b)=>a.length===b.length&&a.every((v,i)=>v===b[i]),ok=(v,n)=>{checks.push({name:n,passed:!!v});if(!v)throw Error(n);};
 const hex=s=>Uint8Array.from(s.match(/../g)||[],x=>parseInt(x,16));
 const adler=b=>{let a=1,c=0;for(let i=0;i<b.length;i++){a=(a+b[i])%65521;c=(c+a)%65521;}return[(c>>>8)&255,c&255,(a>>>8)&255,a&255];};
 const wrap=(raw,output)=>Uint8Array.from([0x78,0x01,...raw,...adler(output)]);
 function pack(bits){const r=new Uint8Array(Math.ceil(bits.length/8));bits.forEach((b,i)=>{r[i>>>3]|=b<<(i&7);});return Array.from(r);}
 function code(symbol){if(symbol<144)return(48+symbol).toString(2).padStart(8,"0");if(symbol<256)return(400+symbol-144).toString(2).padStart(9,"0");if(symbol<280)return(symbol-256).toString(2).padStart(7,"0");return(192+symbol-280).toString(2).padStart(8,"0");}
 const tokenBits=(symbol)=>[...code(symbol)].map(Number),lsb=(x,n)=>Array.from({length:n},(_,i)=>(x>>>i)&1);
 function fixture(name,z,plain){const out=C.inflateZlibFixed(z,plain.length);ok(eq(Array.from(out),Array.from(plain)),name);vectors.push({name,zlib_hex:Array.from(z,x=>x.toString(16).padStart(2,"0")).join(""),expected:H.identityBytes(plain)});}
 function rejects(name,fn,reason){let err=null;try{fn();}catch(e){err=String(e.message||e);}ok(err!==null&&(!reason||err===reason),name);}
 fixture("known zlib empty fixed stream",hex("789c030000000001"),new Uint8Array());
 fixture("known zlib hello fixed stream",hex("789ccb48cdc9c90700062c0215"),Uint8Array.from([104,101,108,108,111]));
 fixture("manual maximum nine-bit literal",hex("7801fb0f0001000100"),Uint8Array.from([255]));
 const abc=Uint8Array.from([97,98,99,97,98,99,97,98,99,97,98,99]);
 const fixedABC=wrap(pack([1,1,0,...tokenBits(97),...tokenBits(98),...tokenBits(99),...tokenBits(263),...Array.from("00010",Number),...tokenBits(256)]),abc);
 fixture("manual overlapping distance-three copy",fixedABC,abc);
 const across=wrap([0,3,0,252,255,97,98,99,...pack([1,1,0,...tokenBits(263),...Array.from("00010",Number),...tokenBits(256)])],abc);
 fixture("stored then fixed cross-block copy",across,abc);
 const rawUnicode=Uint8Array.from([0xe6,0x88,0x91,0xf0,0x9f,0x98,0x80]);
 const storedUnicode=wrap([1,7,0,248,255,...rawUnicode],rawUnicode);
 fixture("stored original UTF8 bytes",storedUnicode,rawUnicode);
 ok(C.utf8Text(rawUnicode)==="我😀","strict UTF8 multibyte decoding");
 const LB=[3,4,5,6,7,8,9,10,11,13,15,17,19,23,27,31,35,43,51,59,67,83,99,115,131,163,195,227,258],LE=[0,0,0,0,0,0,0,0,1,1,1,1,2,2,2,2,3,3,3,3,4,4,4,4,5,5,5,5,0];
 for(let i=0;i<LB.length;i++){const e=(1<<LE[i])-1,len=LB[i]+e,plain=new Uint8Array(len+1).fill(65),z=wrap(pack([1,1,0,...tokenBits(65),...tokenBits(257+i),...lsb(e,LE[i]),0,0,0,0,0,...tokenBits(256)]),plain);fixture("length code "+(257+i)+" maximum extra bits",z,plain);}
 const DB=[1,2,3,4,5,7,9,13,17,25,33,49,65,97,129,193,257,385,513,769,1025,1537,2049,3073,4097,6145,8193,12289,16385,24577],DE=[0,0,0,0,1,1,2,2,3,3,4,4,5,5,6,6,7,7,8,8,9,9,10,10,11,11,12,12,13,13];
 for(let i=0;i<DB.length;i++){const extra=(1<<DE[i])-1,dist=DB[i]+extra,prefix=Uint8Array.from({length:dist},(_,j)=>(j*17+3)&255),plain=new Uint8Array(dist+3);plain.set(prefix);for(let j=0;j<3;j++)plain[dist+j]=plain[j];const il=dist^65535,raw=[0,dist&255,dist>>>8,il&255,il>>>8,...prefix,...pack([1,1,0,...tokenBits(257),...Array.from(i.toString(2).padStart(5,"0"),Number),...lsb(extra,DE[i]),...tokenBits(256)])];const z=wrap(raw,plain);const out=C.inflateZlibFixed(z,plain.length);ok(eq(Array.from(out),Array.from(plain)),"distance code "+i+" maximum extra bits");if(i===29)vectors.push({name:"maximum window distance 32768",zlib_hex:Array.from(z,x=>x.toString(16).padStart(2,"0")).join(""),expected:H.identityBytes(plain)});}
 ok(H.identityBytes(new Uint8Array()).sha256==="e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855","independent empty SHA256 vector");
 ok(H.identityBytes(new Uint8Array()).git_blob==="e69de29bb2d1d6434b8b29ae775ad8c2e48c5391","independent empty Git identity vector");
 ok(H.identityBytes(Uint8Array.from([104,101,108,108,111])).sha256==="2cf24dba5fb0a30e26e83b2ac5b9e29e1b161e5c1fa7425e73043362938b9824","independent hello SHA256 vector");
 ok(C.utf8Text(C.base64Bytes("aGVsbG8=",5))==="hello","known base64 hello vector");
 for(const [name,s,cap]of [["invalid alphabet","@@@@",3],["noncanonical one padding","aGVsbG9=",5],["noncanonical two padding","Zh==",1],["internal padding","Z=g=",2],["extra padding","Zg===",1],["truncated base64","Zg=",1],["base64 output cap","aGVsbG8=",4]])rejects(name,()=>C.base64Bytes(s,cap));
 const hello=hex("789ccb48cdc9c90700062c0215");
 const badAdler=hello.slice();badAdler[badAdler.length-1]^=1;
 rejects("bad Adler32",()=>C.inflateZlibFixed(badAdler,5),"adler32_mismatch");
 const badHeader=hello.slice();badHeader[1]^=1;rejects("bad zlib header",()=>C.inflateZlibFixed(badHeader,5),"zlib_header");
 const dict=hello.slice();dict[1]=0x20;rejects("preset dictionary forbidden",()=>C.inflateZlibFixed(dict,5),"zlib_header");
 rejects("declared decoded length too short",()=>C.inflateZlibFixed(hello,4),"decoded_overflow");
 rejects("declared decoded length too long",()=>C.inflateZlibFixed(hello,6),"zlib_output_or_trailing_data");
 rejects("decoded cap",()=>C.inflateZlibFixed(hello,5,4),"decoded_bound");
 rejects("compressed cap",()=>C.inflateZlibFixed(hello,5,10,4),"compressed_bound");
 rejects("trailing byte",()=>C.inflateZlibFixed(Uint8Array.from([...hello,0]),5),"zlib_output_or_trailing_data");
 rejects("concatenated stream",()=>C.inflateZlibFixed(Uint8Array.from([...hello,...hello]),5),"zlib_output_or_trailing_data");
 rejects("truncated stream",()=>C.inflateZlibFixed(hello.slice(0,-3),5));
 const badStored=storedUnicode.slice();badStored[5]^=1;rejects("stored length complement",()=>C.inflateZlibFixed(badStored,7),"stored_length");
 rejects("dynamic block outside fixed transport",()=>C.inflateZlibFixed(hex("78010500000001"),0),"dynamic_block_outside_fixed_transport");
 rejects("reserved block type",()=>C.inflateZlibFixed(hex("78010700000001"),0),"reserved_block_type");
 rejects("reserved length symbol",()=>C.inflateZlibFixed(wrap(pack([1,1,0,...tokenBits(286),...tokenBits(256)]),new Uint8Array()),0),"reserved_length");
 rejects("copy before start",()=>C.inflateZlibFixed(wrap(pack([1,1,0,...tokenBits(257),0,0,0,0,0,...tokenBits(256)]),new Uint8Array(3)),3),"back_reference_bound");
 for(const [name,b]of [["overlong2",[192,128]],["overlong3",[224,128,128]],["surrogate",[237,160,128]],["aboveUnicode",[244,144,128,128]],["missingContinuation",[226,130]],["badContinuation",[226,65,128]],["strayContinuation",[128]]])rejects("UTF8 "+name,()=>C.utf8Text(Uint8Array.from(b)));
 return{schema:"P196_RECEIPT_FIXED_CODEC_TESTS_V1",status:"PASS",checks,check_count:checks.length,fixed_vectors:vectors,Python_executed:false,network_calls:0,native_processes:0,fixture_authority:false};
}
