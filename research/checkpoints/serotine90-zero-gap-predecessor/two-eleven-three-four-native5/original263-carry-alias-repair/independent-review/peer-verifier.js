function utf8(text) {
  const raw = unescape(encodeURIComponent(text));
  const bytes = new Uint8Array(raw.length);
  for (let i=0;i<raw.length;i++) bytes[i]=raw.charCodeAt(i);
  return bytes;
}
function sha1Bytes(bytes) {
  const length=bytes.length, size=Math.ceil((length+9)/64)*64, data=new Uint8Array(size);
  data.set(bytes);data[length]=128;
  const bits=BigInt(length)*8n;
  for(let i=0;i<8;i++)data[size-1-i]=Number((bits>>BigInt(i*8))&255n);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const w=new Uint32Array(80),rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<size;off+=64){
    for(let i=0;i<16;i++)w[i]=((data[off+4*i]<<24)|(data[off+4*i+1]<<16)|(data[off+4*i+2]<<8)|data[off+4*i+3])>>>0;
    for(let i=16;i<80;i++)w[i]=rol(w[i-3]^w[i-8]^w[i-14]^w[i-16],1)>>>0;
    let a=h0,b=h1,c=h2,d=h3,e=h4;
    for(let i=0;i<80;i++){
      const f=i<20?(b&c)|(~b&d):i<40?b^c^d:i<60?(b&c)|(b&d)|(c&d):b^c^d;
      const k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6;
      const t=(rol(a,5)+f+e+k+w[i])>>>0;e=d;d=c;c=rol(b,30)>>>0;b=a;a=t;
    }
    h0=(h0+a)>>>0;h1=(h1+b)>>>0;h2=(h2+c)>>>0;h3=(h3+d)>>>0;h4=(h4+e)>>>0;
  }
  return [h0,h1,h2,h3,h4].map(x=>x.toString(16).padStart(8,"0")).join("");
}
function gitBlob(text){
  const bytes=utf8(text), prefix=utf8("blob "+bytes.length+"\0"), all=new Uint8Array(prefix.length+bytes.length);
  all.set(prefix);all.set(bytes,prefix.length);return sha1Bytes(all);
}
function pyfn(source,name) {
  const m=new RegExp("^def "+name+"\\(","m").exec(source);
  if(!m)throw Error("Missing function "+name);
  const r=/^(?:def |if __name__)/gm;r.lastIndex=m.index+1;
  const end=r.exec(source);
  return source.slice(m.index,end?end.index:source.length);
}



function sha256Text(text) {
 const bytes=utf8(text), K=[
  0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,
  0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,
  0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,
  0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,
  0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,
  0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,
  0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,
  0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2
 ], state=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19];
 const pad=new Uint8Array(Math.ceil((bytes.length+9)/64)*64);
 pad.set(bytes); pad[bytes.length]=0x80;
 const hi=Math.floor(bytes.length/0x20000000),lo=(bytes.length*8)>>>0;
 for(let i=0;i<4;i++){pad[pad.length-8+i]=(hi>>>(24-8*i))&255;pad[pad.length-4+i]=(lo>>>(24-8*i))&255;}
 const w=new Uint32Array(64),ror=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let base=0;base<pad.length;base+=64) {
  for(let i=0;i<16;i++)w[i]=((pad[base+4*i]<<24)|(pad[base+4*i+1]<<16)|(pad[base+4*i+2]<<8)|pad[base+4*i+3])>>>0;
  for(let i=16;i<64;i++){const a=w[i-15],b=w[i-2];w[i]=(w[i-16]+(ror(a,7)^ror(a,18)^(a>>>3))+w[i-7]+(ror(b,17)^ror(b,19)^(b>>>10)))>>>0;}
  let [a,b,c,d,e,f,g,h]=state;
  for(let i=0;i<64;i++) {
   const t1=(h+(ror(e,6)^ror(e,11)^ror(e,25))+((e&f)^(~e&g))+K[i]+w[i])>>>0;
   const t2=((ror(a,2)^ror(a,13)^ror(a,22))+((a&b)^(a&c)^(b&c)))>>>0;
   h=g;g=f;f=e;e=(d+t1)>>>0;d=c;c=b;b=a;a=(t1+t2)>>>0;
  }
  [a,b,c,d,e,f,g,h].forEach((x,i)=>state[i]=(state[i]+x)>>>0);
 }
 return state.map(x=>x.toString(16).padStart(8,"0")).join("");
}


function reviewOriginal263CarryAlias(input) {
 const checks=[], ck=(name,pass,evidence)=>checks.push({name,pass:!!pass,...(evidence===undefined?{}:{evidence})});
 const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("exact whole original log",gitBlob(input.original_log.content)==="5f3858b969914d20740fafa12bc16c7a37896b30"&&utf8(input.original_log.content).length===63044);
 ck("exact whole repair record",gitBlob(input.repair_record.content)==="2676a68b7612f2d809663696c537ec0948c56238");
 const R=JSON.parse(input.repair_record.content),old=R.before.text,neo=R.after.text,e=R.edit;
 ck("old source identity",gitBlob(old)==="15e214da28e9a557f919cde2f104b6cb99f9d033");
 ck("repaired source identity",gitBlob(neo)==="679145c7099c9b240474804fc64104377522ada9");
 ck("frozen constants identity",gitBlob(input.constants.content)==="1ebf209fd8bd53ce74dd4396bab22bcec4c865ac");
 const C=JSON.parse(input.constants.content.match(/_DATA = json.loads\(r'''([\s\S]*?)'''\)/)[1]);
 for(const row of [...input.sources,...input.audits])ck("exact source/audit "+row.git_blob,gitBlob(row.content)===row.git_blob&&utf8(row.content).length===row.bytes);
 ck("complete five-source/five-audit frozen order",input.sources.length===5&&input.audits.length===5&&eq(input.sources.map(r=>r.module),C.APPLICATION_MODULES)&&eq(input.audits.map(r=>r.module),C.APPLICATION_MODULES));
 ck("original first source is exact selected baseline",old===input.sources[0].content);
 const pos=old.indexOf(e.before);
 ck("one exact intended proof span",e.before==="  · simpa only [hvl0, hvl1, hvl3, hvl4]\n"&&e.after==="  · simp only [hvl0, hvl1, hvl3, hvl4, a]\n"&&old.split(e.before).length===2&&neo.split(e.after).length===2);
 ck("full forward reconstruction",pos===6741&&old.slice(0,pos)+e.after+old.slice(pos+e.before.length)===neo);
 ck("full inverse reconstruction",neo.slice(0,pos)+e.before+neo.slice(pos+e.after.length)===old);
 ck("all bytes outside the selected span remain identical",old.slice(0,pos)===neo.slice(0,pos)&&old.slice(pos+e.before.length)===neo.slice(pos+e.after.length));
 ck("observed line173 alone is replaced",old.split("\n")[172]===e.before.trimEnd()&&neo.split("\n")[172]===e.after.trimEnd()&&old.split("\n").length===neo.split("\n").length);
 const name="two_incoming_two_eleven_three_four_profile";
 const header=s=>s.slice(s.indexOf("theorem "+name),s.indexOf(":= by",s.indexOf("theorem "+name))).trimEnd();
 ck("complete full13 public type is unchanged",header(old)===header(neo)&&header(old)===C.APPLICATION_PUBLIC_TYPES[C.APPLICATION_AUDITS[0]].trimEnd()&&C.APPLICATION_EXPLICIT_ARGUMENT_COUNTS[C.APPLICATION_AUDITS[0]]===13);
 ck("complete full13 audit stays literal",input.audits[0].git_blob==="f3b3c7ec1b192fcbfec119e178e35eed3b4f7e8a"&&input.audits[0].content.includes(header(old).replace("theorem "+name,"example")+" := by"));
 ck("all private declarations imports and options are untouched",old.slice(0,old.indexOf("theorem "+name))===neo.slice(0,neo.indexOf("theorem "+name))&&eq(old.match(/^import .*$/gm),neo.match(/^import .*$/gm))&&eq(old.match(/^set_option .*$/gm),neo.match(/^set_option .*$/gm)));
 ck("the existing local alias is unfolded explicitly",old.includes("let a := carry v 2")&&neo.includes("let a := carry v 2")&&e.after.includes(", a]"));
 const left=["0","1","carry v 2","b","c"],right=["0","1","a","b","c"];
 ck("recorded list goal becomes reflexive under its existing definition",!eq(left,right)&&eq(left,right.map(x=>x==="a"?"carry v 2":x)));
 const lines=input.original_log.content.replace(/^\uFEFF/,"").split(/\r?\n/).map(l=>l.replace(/^\d{4}-\d\d-\d\dT\d\d:\d\d:\d\d(?:\.\d+)?Z /,""));
 ck("original source run job and log are bound",R.original.source==="8dfdeaf96b54bbb6af66b111e756378774b11cba"&&R.original.run===51968590676&&R.original.job===160678017165&&R.original.log===input.original_log.git_blob);
 ck("actual diagnostic names line173 and closing assumption",lines.some(l=>l.includes("ZeroGapTwoElevenThreeFourIncomingProfile.lean:173:4: tactic 'assumption' failed")));
 ck("actual context confirms exact alias and residual goal",lines.includes("a : Nat := carry v 2")&&lines.includes("⊢ [0, 1, carry v 2, b, c] = [0, 1, a, b, c]"));
 ck("actual build exits1 and no timeout exit is observed",lines.some(l=>l.includes("Process completed with exit code 1."))&&!lines.some(l=>l.includes("Process completed with exit code 124."))&&R.original.lean_exit_code===1);
 ck("no FIRST or acceptance was completed",!lines.some(l=>l.startsWith("[kernel replay]"))&&!lines.some(l=>l.includes('"schema": "COMPACT_NATIVE5_ACCEPTANCE_V1"'))&&!lines.some(l=>l.startsWith("ALL CHECKS PASSED"))&&R.original.first_replays===0&&R.original.new_accepted_endpoints===0);
 const objects=[];for(const l of lines)if(l.startsWith("{")&&l.endsWith("}"))try{objects.push(JSON.parse(l));}catch{}
 const compiler=objects.find(x=>x.schema==="COMPACT_NATIVE5_COMPILER_OBSERVATION_V1"),fetch=objects.find(x=>x.status==="COMPLETE257_AND_LOCAL255_251_239_RAW_VIEWS_AUTHENTICATED"),restore=objects.find(x=>x.status==="EXACT_ACCEPTED_FOUR_MODULES_28_PRODUCTS_READY"),col=objects.find(x=>Object.hasOwn(x,"copied_files"));
 ck("exact compiler observation passed before intake",compiler?.status==="EXACT_COMPILER_VERSION_PASSED"&&compiler.source_commit===R.original.source&&compiler.compiler_version===C.COMPILER_VERSION&&compiler.acceptance_claimed===false);
 ck("original257 was authenticated in one acquisition",fetch?.current_parent_acquisitions===1&&fetch.old_provider_acquisitions===0&&fetch.archive.bytes===1910172905&&fetch.archive.sha256==="380dc451901e27ad1f1e08780624bf78a848c10734a3913d97a658467fe32f21");
 ck("genuine28 restoration preceded the failed build",restore?.retained_products===28&&restore.retained_modules===4&&restore.genuine_ledger_bytes===10474&&restore.foundation_ledger_key_present===false&&eq(restore.retained_native2_keys,C.NATIVE2_RETAINED_KEYS));
 const missing=col?.missing||[],fresh=C.APPLICATION_FRESH_PRODUCT_PATHS;
 const absent=fresh.filter(p=>missing.includes(p)),partial=fresh.filter(p=>!missing.includes(p)),receipts=missing.filter(p=>!fresh.includes(p));
 ck("collector preserves complete original257 with no custody errors",col?.copied_files===239&&col.original257_complete_zip_retained===true&&col.current_parent_acquisitions===1&&col.current_parent_acquisition_count_known===true&&eq(col.custody_errors,[])&&eq(col.unverified_diagnostic_files,{}));
 ck("34 products missing; only a failed partial ilean remains",fresh.length===35&&absent.length===34&&eq(partial,["lean/.lake/build/lib/lean/P196/Actual196NongrowthAdjacency/ZeroGapTwoElevenThreeFourIncomingProfile.ilean"]));
 ck("none of the five fresh modules has a complete product set",C.APPLICATION_MODULES.every(m=>absent.some(p=>p.includes(m.replaceAll(".","/")+"."))));
 ck("six downstream receipts absent and no acceptance claimed",missing.length===40&&receipts.length===6&&receipts.includes(C.APPLICATION_RUNTIME+"-acceptance.json")&&receipts.includes(C.APPLICATION_RUNTIME+"-after.json")&&receipts.includes(C.APPLICATION_RUNTIME+"-full-imported-audits.json")&&col.acceptance_claimed===false);
 const scan=[];
 for(const row of input.sources.slice(1)){
  const lets=[...row.content.matchAll(/^\s*let\s+([A-Za-z0-9_]+)/gm)].map(m=>m[1]);
  const sites=row.content.split("\n").flatMap((l,i)=>/\bsimpa? only\b/.test(l)?[{line:i+1,text:l}]:[]);
  scan.push({module:row.module,git_blob:row.git_blob,local_let_aliases:lets,simp_sites:sites});
  if(row.module.endsWith(".ZeroGapTwoElevenThreeFourHighCutFifthProfile")){
   ck("other generic fifth e is explicit and no alias list closure remains",eq(lets,["e"])&&row.content.includes("let e := carry q (Q-5)")&&row.content.includes("change (14+1)%10 + (14+e)%10 = t 4 at heq4")&&row.content.includes("e, he, rfl, ht4, htl5")&&!row.content.slice(row.content.indexOf("let e :=")).includes("simpa only"));
  }else ck("no local-let carry alias in "+row.module,lets.length===0);
 }
 ck("narrow scan covers all other four source bodies",scan.length===4&&scan.every(x=>x.simp_sites.length>0));
 ck("source repair adds no premise axiom dependency or admission",R.status==="SOURCE_ONLY_NATIVE_PENDING"&&R.public_header_unchanged===true&&R.imported_audit_unchanged===input.audits[0].git_blob&&!/\bsorry\b|\badmit\b/.test(neo));
 return {
  schema:"p196-original263-carry-alias-independent-checks-v1",
  status:checks.every(x=>x.pass)?"PASS_SOURCE_REPAIR_NATIVE_PENDING":"FAIL",
  check_count:checks.length,checks,failed:checks.filter(x=>!x.pass),
  source_before:R.before.source_git_blob,source_after:R.after.source_git_blob,
  original_log:input.original_log.git_blob,
  diagnosis:{line:173,goal:R.original.actual_goal,local_alias:R.original.local_definition,exit_code:1,timeout_observed:false,first_replays:0,accepted_endpoints:0},
  complete_inverse:{stages:1,positions:1,character_position:pos,utf8_byte_position:utf8(old.slice(0,pos)).length,remove:e.before,insert:e.after},
  other_four_same_pattern_review:scan,additional_suspect_locations:[],
  failed_inventory:{missing:40,missing_products:absent,partial_excluded:partial,missing_receipts:receipts},
  operations:{provider_acquisitions:0,archive_acquisitions:0,native:0,ref_changes:0,lean_source_edits:0},
  qualification:"Exact saved-log and narrow source review; no native acceptance. The other-four check is limited to the observed local-let/list-closure pattern."
 };
}
