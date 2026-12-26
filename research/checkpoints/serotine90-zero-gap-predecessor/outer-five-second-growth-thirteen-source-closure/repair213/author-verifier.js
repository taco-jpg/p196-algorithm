"use strict";
// Independent source-only gate verification. No Python, Lean, provider, filesystem or network execution.
 const utf8=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=utf8(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+utf8(s).length+"\0"+s);


function sha256Text(s) {
 const a=Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0)), n=a.length;
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19], R=(x,n)=>(x>>>n)|(x<<(32-n));
 a.push(128);while(a.length%64!==56)a.push(0);
 for(const word of [Math.floor(n/536870912),(n*8)>>>0])for(let k=3;k>=0;k--)a.push((word>>>(k*8))&255);
 for(let off=0;off<a.length;off+=64){
  const w=new Array(64);for(let i=0;i<16;i++)w[i]=(a[off+4*i]<<24)|(a[off+4*i+1]<<16)|(a[off+4*i+2]<<8)|a[off+4*i+3];
  for(let i=16;i<64;i++){const x=w[i-15],y=w[i-2];w[i]=(w[i-16]+(R(x,7)^R(x,18)^(x>>>3))+w[i-7]+(R(y,17)^R(y,19)^(y>>>10)))|0;}
  let [a0,b,c,d,e,f,g,h]=H;
  for(let i=0;i<64;i++){const t1=(h+(R(e,6)^R(e,11)^R(e,25))+((e&f)^(~e&g))+K[i]+w[i])|0,t2=((R(a0,2)^R(a0,13)^R(a0,22))+((a0&b)^(a0&c)^(b&c)))|0;h=g;g=f;f=e;e=(d+t1)|0;d=c;c=b;b=a0;a0=(t1+t2)|0;}
  [a0,b,c,d,e,f,g,h].forEach((v,i)=>H[i]=(H[i]+v)|0);
 }
 return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}

function literalAssignment(source,name){
 const re=new RegExp("^"+name+"\\s*=\\s*","m");const m=re.exec(source);if(!m)throw Error("Missing assignment "+name);
 let i=m.index+m[0].length;
 if(source.startsWith("json.loads(r'''",i)){const start=i+"json.loads(r'''".length,end=source.indexOf("''')",start);if(end<0)throw Error("Unclosed JSON");return JSON.parse(source.slice(start,end));}
 const skip=()=>{while(i<source.length){if(/\s/.test(source[i])){i++;continue;}if(source[i]==="#"){while(i<source.length&&source[i]!=="\n")i++;continue;}break;}};
 const parse=()=>{skip();const ch=source[i];
  if(ch==='"'||ch==="'"){const q=ch;let result="";i++;while(i<source.length){const c=source[i++];if(c===q)return result;if(c!=="\\"){result+=c;continue;}const e=source[i++];if(e==="n")result+="\n";else if(e==="r")result+="\r";else if(e==="t")result+="\t";else if(e==="b")result+="\b";else if(e==="f")result+="\f";else if(e==="u"||e==="x"){const n=e==="u"?4:2;const hex=source.slice(i,i+n);if(!/^[0-9a-fA-F]+$/.test(hex)||hex.length!==n)throw Error("Bad escape");result+=String.fromCharCode(parseInt(hex,16));i+=n;}else if(e==="\n"){}else if(e==="\\"||e===q||e==='"'||e==="'")result+=e;else throw Error("Unknown escape "+e);}throw Error("Unclosed string");}
  if(ch==="["||ch==="("){i++;const out=[],close=ch==="["?"]":")";skip();if(source[i]===close){i++;return out;}while(true){out.push(parse());skip();if(source[i]===close){i++;return out;}if(source[i++]!==",")throw Error("Missing comma "+name+" "+i);skip();if(source[i]===close){i++;return out;}}}
  if(ch==="{"){i++;const out={};skip();if(source[i]==="}"){i++;return out;}while(true){const key=parse();if(typeof key!=="string")throw Error("Nonstring dict key");skip();if(source[i++]!==":")throw Error("Missing colon");out[key]=parse();skip();if(source[i]==="}"){i++;return out;}if(source[i++]!==",")throw Error("Missing dict comma "+name+" "+i);skip();if(source[i]==="}"){i++;return out;}}}
  for(const [word,value]of [["None",null],["True",true],["False",false],["null",null],["true",true],["false",false]])if(source.startsWith(word,i)&&!/[a-zA-Z_0-9]/.test(source[i+word.length]||"")){i+=word.length;return value;}
  const n=/^-?\d+/.exec(source.slice(i));if(n){i+=n[0].length;const value=Number(n[0]);if(!Number.isSafeInteger(value))throw Error("Unsafe integer literal "+name);return value;}
  throw Error("Nonliteral assignment "+name+" at "+i+": "+source.slice(i,i+80));
 };return parse();
}


function verifyOriginal213TwoRepairs(input){
 const checks=[],check=(name,ok,evidence)=>checks.push({name,pass:!!ok,...(evidence===undefined?{}:{evidence})});
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const stripProof=(s)=>s.slice(0,s.indexOf(" := by"));
 function declarations(s){const marks=[...s.matchAll(/^(private )?(theorem|def|abbrev|inductive|structure)\s+([^\s(:]+)/gm)];return marks.map((m,i)=>({private:!!m[1],kind:m[2],name:m[3],text:s.slice(m.index,marks[i+1]?.index??s.length)}));}
 const rows=input.inverse.files;
 check("Exactly two repaired source files and two actual edit stages",rows.length===2&&rows.every(x=>x.stages.length===1)&&input.inverse.counts.files===2&&input.inverse.counts.stages===2);
 const originalPins=["bdc16e6865fd9f93fe87a2355ce33d42411353db","e1b6189e7b58051c7d0973feab09d472106ffebf"];
 const selectedPins=["dec2fcc3358dbc7ca0fbaa8f3e4d8043d9ca4338","248339fbb01ee28788556f5d7aef1d7b2644f3a1"];
 const details=[];
 for(const [ordinal,row] of rows.entries()){
  const stage=row.stages[0],positions=[];let p=0;
  while((p=row.before.indexOf(stage.old,p))>=0){positions.push(p);p+=stage.old.length;}
  check("Exact source identities "+ordinal,git(row.before)===originalPins[ordinal]&&git(row.after)===selectedPins[ordinal]&&stage.before_git_blob===originalPins[ordinal]&&stage.after_git_blob===selectedPins[ordinal]);
  check("One exact source position "+ordinal,positions.length===1&&stage.occurrences===1&&same(positions,stage.positions));
  const forward=row.before.slice(0,positions[0])+stage.new+row.before.slice(positions[0]+stage.old.length);
  const reverse=row.after.slice(0,positions[0])+stage.old+row.after.slice(positions[0]+stage.new.length);
  check("Complete forward and inverse "+ordinal,forward===row.after&&reverse===row.before);
  check("All bytes outside actual repair span unchanged "+ordinal,row.before.slice(0,positions[0])===row.after.slice(0,positions[0])&&row.before.slice(positions[0]+stage.old.length)===row.after.slice(positions[0]+stage.new.length));
  const before=declarations(row.before),after=declarations(row.after);
  const changed=before.filter((d,i)=>d.text!==after[i]?.text).map(d=>d.name);
  check("Declaration names and order unchanged "+ordinal,same(before.map(x=>[x.private,x.kind,x.name]),after.map(x=>[x.private,x.kind,x.name])));
  check("Only the exact reported proof changes "+ordinal,same(changed,ordinal===0?["allStates_node_intro"]:["eight_delay_zero"]));
  const h0=before.filter(x=>x.kind==="theorem"&&!x.private).map(x=>stripProof(x.text)),h1=after.filter(x=>x.kind==="theorem"&&!x.private).map(x=>stripProof(x.text));
  check("Every public theorem type is byte-exact "+ordinal,same(h0,h1));
  check("Every definition and structure is byte-exact "+ordinal,before.every((d,i)=>d.kind==="theorem"||d.text===after[i].text));
  const imports=s=>[...s.matchAll(/^import (.+)$/gm)].map(m=>m[0]),options=s=>[...s.matchAll(/^set_option (.+)$/gm)].map(m=>m[0]),audits=s=>[...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[0]);
  check("Imports options and audit declarations unchanged "+ordinal,same(imports(row.before),imports(row.after))&&same(options(row.before),options(row.after))&&same(audits(row.before),audits(row.after)));
  check("No proof hole native decision or metaprogram introduced "+ordinal,!/\b(?:sorry|admit|axiom|native_decide|unsafe|elab)\b/.test(stage.new));
  details.push({file:row.name,original_git_blob:git(row.before),selected_git_blob:git(row.after),original_utf8_bytes:utf8(row.before).length,selected_utf8_bytes:utf8(row.after).length,declaration_count:before.length,unchanged_declarations:before.length-changed.length,changed_declarations:changed,public_theorem_count:h0.length,source_audits:audits(row.after)});
 }
 check("Exact original whole saved log",git(input.original_log)==="b72778aec88350f96e7c912985275b6f477ce55c"&&utf8(input.original_log).length===72071);
 const line=input.original_log.split("\n").find(x=>x.includes('"status": "ORIGINAL_BUILD_DIAGNOSTIC_TAIL"'));
 const diag=JSON.parse(line.slice(line.indexOf("{")));
 check("Actual failed original213 run and report pin",diag.run_id==="51904249085"&&diag.source_commit==="c2d5f8ca8374eb025298a518dc49a11cbd6a3384"&&diag.report_identity.computed_git_blob==="2916089dc8412ca3c970f0913d4cf09f97399280"&&diag.report_identity.bytes===833761&&diag.build_phase.status==="failed"&&diag.build_phase.returncode===1);
 check("Preserve exact8000-character diagnostic scope",diag.build_phase.diagnostic_tail.length===8000&&same(diag,input.diagnostic));
 const tail=diag.build_phase.diagnostic_tail;
 check("DoubleGrowth failure is the actual unresolved Boolean node goal",tail.includes("ZeroGapNineFifteenDoubleGrowthCertificates.lean:122:51: unsolved goals")&&tail.includes("⊢ (true && (true && true)) = true"));
 check("SecondGrowth failure is the actual private61 Omega site",tail.includes("ZeroGapOuterFiveSecondGrowth.lean:61:2: omega could not prove the goal")&&tail.includes("e := ↑(x + 0) / 10")&&tail.includes("f := ↑(8 + c) / 10"));
 check("Separate FiveRow stack overflow remains unmodified and unlocated",tail.includes("ZeroGapNineFifteenFiveRowCertificates")&&tail.includes("Stack overflow detected. Aborting.")&&rows.every(x=>!x.name.includes("FiveRowCertificates")));
 check("DoubleGrowth repair is only a final definitional reflexivity step",rows[0].stages[0].new===rows[0].stages[0].old+"  rfl\n");
 const eight=declarations(rows[1].after).find(x=>x.name==="eight_delay_zero");
 const oldEight=declarations(rows[1].before).find(x=>x.name==="eight_delay_zero");
 check("Eight-delay scalar hypotheses unchanged",stripProof(eight.text)===stripProof(oldEight.text));
 check("Explicit residue and quotient normalization steps present",
   ['have hsmall : 8 + c < 10 := by omega','simp only [Nat.add_zero, Nat.mod_eq_of_lt hsmall] at he','have hc0 : c = 0 := by omega','rw [hc0] at hb','have hxsmall : x < 10 := by omega','rw [Nat.mod_eq_of_lt hxsmall] at he'].every(x=>eight.text.includes(x)));
 const start="private def cut1_root";
 check("Entire DoubleGrowth finite-data and certificate suffix unchanged",rows[0].before.slice(rows[0].before.indexOf(start))===rows[0].after.slice(rows[0].after.indexOf(start))&&rows[0].before.includes(start));
 const publicDetails=[];
 for(const [i,row] of rows.entries()){
  const sourceAPI=input.api.sources[i],audit=input.audits[i];
  check("Selected source API and original imported-audit identity "+i,sourceAPI.selected.git_blob===selectedPins[i]&&git(audit.text)===audit.pin&&sourceAPI.unchanged_imported_audit.git_blob===audit.pin);
  const endpoints=sourceAPI.audited_endpoints,headers=sourceAPI.public_theorems;
  let valid=true;
  for(const name of endpoints){
   const h=headers.find(x=>x.name===name),qualified=sourceAPI.module+"."+name,example=h.header.replace(/^theorem\s+\w+/,"example");
   valid=valid&&row.after.split(h.header+" := by").length-1===1&&audit.text.split(example+" := by").length-1===1&&input.old_gate_types[qualified]===h.header&&input.old_gate_arities[qualified]===h.arity;
   publicDetails.push({endpoint:qualified,arity:h.arity,header:h.header,audit_git_blob:audit.pin});
  }
  check("All full imported boundaries and historical gate types exact "+i,valid&&[...audit.text.matchAll(/^example\b/gm)].length===endpoints.length);
 }
 check("Four registered full arities remain0/27/28/28",same(publicDetails.map(x=>x.arity),[0,27,28,28])&&publicDetails.reduce((n,x)=>n+x.arity,0)===83);
 check("Public constructor and actual-row theorem proof bodies remain byte-exact",details[0].changed_declarations[0]==="allStates_node_intro"&&details[1].changed_declarations[0]==="eight_delay_zero"&&details.reduce((n,x)=>n+x.unchanged_declarations,0)===5032);
 check("No controller scope or resource edit",same(input.execution,{lean:0,python:0,provider:0,artifact:0,refs:0,finite_census:0})&&input.inverse.preserved.resource_changes===0);
 return {schema:"p196-original213-two-repairs-author-verification-v1",status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_NATIVE_PENDING":"FAIL",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass),checks,source_details:details,full_registered_interfaces:publicDetails,
 qualification:{actual_failure_source_repair:true,unchanged_public_types:true,unchanged_finite_data:true,unchanged_resources:true,native_execution:false,original_acceptance:false,original_log_git_only:true,full_report_body_acquired:false,separate_FiveRow_overflow_not_repaired:true,finite_census_repeated:false}};
}
