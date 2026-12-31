function syntheticDecoderTests(decoderBody, H, pakoInflate, pakoDeflate) {
 const D = new Function(decoderBody)()(H, pakoInflate);
 const alpha="ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz0123456789+/";
 function b64(a){let s="";for(let i=0;i<a.length;i+=3){const x=a[i],y=a[i+1]||0,z=a[i+2]||0;s+=alpha[x>>2]+alpha[((x&3)<<4)|(y>>4)]+(i+1<a.length?alpha[((y&15)<<2)|(z>>6)]:"=")+(i+2<a.length?alpha[z&63]:"=");}return s;}
 const sorted=x=>Array.isArray(x)?x.map(sorted):x&&typeof x==="object"?Object.fromEntries(Object.keys(x).sort().map(k=>[k,sorted(x[k])])):x;
 const json=x=>JSON.stringify(sorted(x)).replace(/[\u0080-\uffff]/g,c=>"\\u"+c.charCodeAt(0).toString(16).padStart(4,"0"));
 const crc=a=>{let c=0xffffffff;for(const b of a){c^=b;for(let j=0;j<8;j++)c=(c>>>1)^((c&1)?0xedb88320:0);}return(c^0xffffffff)>>>0;};
 function storedGzip(raw){
  const parts=[Uint8Array.from([31,139,8,0,0,0,0,0,0,3])];
  for(let at=0;at<raw.length||at===0;){const n=Math.min(65535,raw.length-at),last=at+n===raw.length;
   const b=new Uint8Array(n+5);b[0]=last?1:0;b[1]=n&255;b[2]=n>>>8;b[3]=(~n)&255;b[4]=((~n)>>>8)&255;b.set(raw.subarray(at,at+n),5);parts.push(b);at+=n;if(last)break;}
  const tail=new Uint8Array(8),c=crc(raw);for(let i=0;i<4;i++){tail[i]=(c>>>(8*i))&255;tail[4+i]=(raw.length>>>(8*i))&255;}parts.push(tail);
  const out=new Uint8Array(parts.reduce((n,a)=>n+a.length,0));let at=0;for(const a of parts){out.set(a,at);at+=a.length;}return out;
 }
 function fixture(mode="dynamic",alter=null){
  let seed=7919;const random=new Uint8Array(90000);
  for(let i=0;i<random.length;i++){seed=(Math.imul(seed,1664525)+1013904223)>>>0;random[i]=seed>>>24;}
  const contents={"generated/large.txt":H.utf8("fixture-only\n".repeat(18000)),"generated/random.bin":random,
   "generated/你好.txt":H.utf8("我和你\n"),"generated/empty.txt":new Uint8Array(0)};
  const records=[],files={};
  for(const path of Object.keys(contents).sort()){const row={path,deleted:false,mode:"100644",...D.identity(contents[path])};records.push(row);files[path]={...row,data:b64(contents[path])};}
  records.push({path:"obsolete/old.txt",deleted:true});files["obsolete/old.txt"]={deleted:true};
  const e={schema:"p196.terminal.generated-patch.v1",files};
  if(alter)alter(e,records,contents);
  const raw=H.utf8(json(e)+"\n");
  const gz=mode==="stored"?storedGzip(raw):pakoDeflate.gzip(raw,{level:6,strategy:mode==="fixed"?4:0});
  if(mode==="fixed")gz[8]=0; // Synthetic fixed-block body with the pinned producer level6 header.
  return {records,files:e.files,contents,raw,gz,rawPin:D.identity(raw)};
 }
 function frame(f,mutate=null){
  const gz=f.gz,wire=b64(gz),parts=[];
  for(let i=0;i<wire.length;i+=32768)parts.push(wire.slice(i,i+32768));
  const header={raw:f.rawPin,gzip:D.identity(gz),parts:parts.length,wire_bytes:wire.length,records:f.records};
  const lines=["TERMINAL_GENERATED_BEGIN "+json(header),...parts.map((data,index)=>"TERMINAL_GENERATED_CHUNK "+json({index,data,sha256:H.sha256(H.utf8(data))})),"TERMINAL_GENERATED_END "+H.sha256(H.utf8(wire))];
  if(mutate)mutate(lines,header);
  return lines.join("\n")+"\n";
 }
 const checks=[];
 function run(name,fn,reject=false){let error=null,result=null;try{result=fn();}catch(e){error=String(e);}const pass=reject?error!==null:error===null;checks.push({name,expected:reject?"REJECT":"PASS",pass,error});return result;}
 const options={context:{run_id:"SYNTHETIC",job_id:"SYNTHETIC"}};
 const syntheticOptions={context:{run_id:"1",job_id:"2"}};
 const dynamic=fixture(),dynamicLog=frame(dynamic);
 run("dynamic complete five-record roundtrip",()=>{const out=D.decode(dynamicLog,syntheticOptions);if(out.file_count!==5||Object.keys(out.files).length!==5)throw Error("file count");for(const [path,bytes]of Object.entries(dynamic.contents)){const got=D.fromBase64(out.files[path].data_base64,bytes.length);if(got.length!==bytes.length||got.some((b,i)=>b!==bytes[i]))throw Error(path+" bytes");}if(out.files["obsolete/old.txt"].deleted!==true)throw Error("deletion");});
 run("fixed Huffman complete roundtrip",()=>D.decode(frame(fixture("fixed")),syntheticOptions));
 run("stored DEFLATE complete roundtrip",()=>D.decode(frame(fixture("stored")),syntheticOptions));
 run("indexed out-of-order chunks rejoin",()=>D.decode(frame(dynamic,lines=>{const middle=lines.slice(1,-1).reverse();lines.splice(1,lines.length-2,...middle);}),syntheticOptions));
 run("GitHub timestamp and CRLF",()=>D.decode(dynamicLog.trimEnd().split("\n").map(l=>"2026-12-30T11:00:00.1234567Z "+l).join("\r\n")+"\r\n",syntheticOptions));
 run("one allowlisted complete export",()=>D.decode(dynamicLog,{...syntheticOptions,allowPaths:dynamic.records.map(r=>r.path)}));
 run("no frames",()=>D.decode("ordinary log only\n"),true);
 run("missing END",()=>D.decode(dynamicLog.split("\n").filter(l=>!l.startsWith("TERMINAL_GENERATED_END")).join("\n")),true);
 run("missing indexed chunk",()=>D.decode(frame(dynamic,l=>l.splice(2,1))),true);
 run("duplicate indexed chunk",()=>D.decode(frame(dynamic,l=>l.splice(2,0,l[1]))),true);
 run("duplicate BEGIN",()=>D.decode(frame(dynamic,l=>l.splice(1,0,l[0]))),true);
 run("chunk SHA tamper",()=>D.decode(frame(dynamic,l=>{const x=JSON.parse(l[1].slice(25));x.sha256="0".repeat(64);l[1]="TERMINAL_GENERATED_CHUNK "+json(x);})),true);
 run("whole-wire END tamper",()=>D.decode(frame(dynamic,l=>l[l.length-1]="TERMINAL_GENERATED_END "+"0".repeat(64))),true);
 run("duplicate header JSON key",()=>D.decode(frame(dynamic,l=>l[0]=l[0].replace('"parts":','"parts":999,"parts":'))),true);
 run("raw SHA tamper",()=>D.decode(frame(dynamic,(l,h)=>{h.raw={...h.raw,sha256:"0".repeat(64)};l[0]="TERMINAL_GENERATED_BEGIN "+json(h);})),true);
 run("gzip SHA tamper",()=>D.decode(frame(dynamic,(l,h)=>{h.gzip={...h.gzip,sha256:"0".repeat(64)};l[0]="TERMINAL_GENERATED_BEGIN "+json(h);})),true);
 run("gzip CRC with all outer pins updated",()=>{const f=fixture();f.gz=f.gz.slice();f.gz[f.gz.length-8]^=1;return D.decode(frame(f));},true);
 run("gzip ISIZE with all outer pins updated",()=>{const f=fixture();f.gz=f.gz.slice();f.gz[f.gz.length-4]^=1;return D.decode(frame(f));},true);
 run("trailing DEFLATE bytes with all outer pins updated",()=>{const f=fixture(),g=new Uint8Array(f.gz.length+1);g.set(f.gz.subarray(0,f.gz.length-8));g.set(f.gz.subarray(f.gz.length-8),f.gz.length-7);f.gz=g;return D.decode(frame(f));},true);
 run("gzip nonzero mtime",()=>{const f=fixture();f.gz=f.gz.slice();f.gz[4]=1;return D.decode(frame(f));},true);
 run("gzip optional filename flag",()=>{const f=fixture();f.gz=f.gz.slice();f.gz[3]=8;return D.decode(frame(f));},true);
 run("embedded file hash tamper with outer pins updated",()=>D.decode(frame(fixture("dynamic",(e,r)=>{e.files[r[0].path].sha256=r[0].sha256="0".repeat(64);}))),true);
 run("embedded/header disagreement",()=>D.decode(frame(fixture("dynamic",(e,r)=>{e.files[r[0].path].mode="100755";}))),true);
 run("path traversal",()=>D.decode(frame(fixture("dynamic",(e,r)=>{const row=r[0],old=row.path;row.path="../escape";e.files[row.path]={...e.files[old],path:row.path};delete e.files[old];}))),true);
 run("undeclared embedded file",()=>D.decode(frame(fixture("dynamic",e=>e.files["generated/extra"]={deleted:true}))),true);
 run("deletion metadata mismatch",()=>D.decode(frame(fixture("dynamic",e=>e.files["obsolete/old.txt"]={deleted:false}))),true);
 run("caller allowlist rejection",()=>D.decode(dynamicLog,{allowPaths:[]}),true);
 run("consumer raw cap",()=>D.decode(dynamicLog,{maxRawBytes:100}),true);
 run("consumer file cap",()=>D.decode(dynamicLog,{maxFileBytes:1}),true);
 run("external raw pin mismatch",()=>D.decode(dynamicLog,{expectedRaw:{...dynamic.rawPin,sha256:"0".repeat(64)}}),true);
 run("external log pin mismatch",()=>D.decode(dynamicLog,{expectedLog:{...H.pin(dynamicLog),git_blob:"0".repeat(40)}}),true);
 run("invalid base64 nonzero pad bits",()=>D.fromBase64("QR==",1),true);
 run("invalid base64 pad placement",()=>D.fromBase64("=Q==",1),true);
 run("unpaired Unicode path",()=>D.decode(frame(fixture("dynamic",(e,r)=>{const row=r[0],old=row.path;row.path="generated/"+String.fromCharCode(0xd800);e.files[row.path]={...e.files[old],path:row.path};delete e.files[old];}))),true);
 return {schema:"p196.terminal.generated-decoder.synthetic-tests.v1",input_kind:"SYNTHETIC_ONLY_NO_JOB_LOG",checks,pass:checks.filter(x=>x.pass).length,fail:checks.filter(x=>!x.pass).length,original_job_inputs:0,artifacts_acquired:0,native_actions:0,
  fixture_summary:{dynamic:{raw:dynamic.rawPin,gzip:D.identity(dynamic.gz),log:H.pin(dynamicLog),parts:Math.ceil(b64(dynamic.gz).length/32768),first_deflate_block_type:(dynamic.gz[10]>>>1)&3}},
  sample_fixture_log:dynamicLog};
}
