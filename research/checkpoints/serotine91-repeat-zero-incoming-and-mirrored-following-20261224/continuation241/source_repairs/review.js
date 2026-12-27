(function(){
const sha256=function sha256Text(s) {
 const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);else if(n<2048)b.push(192|(n>>>6),128|(n&63));else if(n<65536)b.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else b.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}
 const bytes=b.length,bitlen=bytes*8;b.push(128);while(b.length%64!==56)b.push(0);for(let j=7;j>=0;j--)b.push(j>=4?Math.floor(bitlen/2**(8*j))&255:(bitlen>>>8*j)&255);
 const K=[0x428a2f98,0x71374491,0xb5c0fbcf,0xe9b5dba5,0x3956c25b,0x59f111f1,0x923f82a4,0xab1c5ed5,0xd807aa98,0x12835b01,0x243185be,0x550c7dc3,0x72be5d74,0x80deb1fe,0x9bdc06a7,0xc19bf174,0xe49b69c1,0xefbe4786,0x0fc19dc6,0x240ca1cc,0x2de92c6f,0x4a7484aa,0x5cb0a9dc,0x76f988da,0x983e5152,0xa831c66d,0xb00327c8,0xbf597fc7,0xc6e00bf3,0xd5a79147,0x06ca6351,0x14292967,0x27b70a85,0x2e1b2138,0x4d2c6dfc,0x53380d13,0x650a7354,0x766a0abb,0x81c2c92e,0x92722c85,0xa2bfe8a1,0xa81a664b,0xc24b8b70,0xc76c51a3,0xd192e819,0xd6990624,0xf40e3585,0x106aa070,0x19a4c116,0x1e376c08,0x2748774c,0x34b0bcb5,0x391c0cb3,0x4ed8aa4a,0x5b9cca4f,0x682e6ff3,0x748f82ee,0x78a5636f,0x84c87814,0x8cc70208,0x90befffa,0xa4506ceb,0xbef9a3f7,0xc67178f2];
 const H=[0x6a09e667,0xbb67ae85,0x3c6ef372,0xa54ff53a,0x510e527f,0x9b05688c,0x1f83d9ab,0x5be0cd19],R=(x,n)=>(x>>>n)|(x<<(32-n));
 for(let o=0;o<b.length;o+=64){const w=new Array(64);for(let j=0;j<16;j++)w[j]=((b[o+j*4]<<24)|(b[o+j*4+1]<<16)|(b[o+j*4+2]<<8)|b[o+j*4+3])>>>0;for(let j=16;j<64;j++){let a=w[j-15],z=w[j-2];w[j]=(w[j-16]+(R(a,7)^R(a,18)^(a>>>3))+w[j-7]+(R(z,17)^R(z,19)^(z>>>10)))>>>0;}
 let [a,c,d,e,f,g,h,i]=H;for(let j=0;j<64;j++){const t1=(i+(R(f,6)^R(f,11)^R(f,25))+((f&g)^((~f)&h))+K[j]+w[j])>>>0,t2=((R(a,2)^R(a,13)^R(a,22))+((a&c)^(a&d)^(c&d)))>>>0;i=h;h=g;g=f;f=(e+t1)>>>0;e=d;d=c;c=a;a=(t1+t2)>>>0;}[a,c,d,e,f,g,h,i].forEach((v,j)=>H[j]=(H[j]+v)>>>0);}
 return {bytes,sha256:H.map(x=>x.toString(16).padStart(8,"0")).join("")};};
const review=function reviewRepairs(input, sha256) {
  const checks = [], per = {following:[],twelve:[]};
  function check(scope,id,ok,detail) {
    if(!ok) throw Error(scope+":"+id);
    const r={id,pass:true}; if(detail!==undefined)r.detail=detail;
    checks.push({scope,...r}); if(per[scope])per[scope].push(r);
  }
  function utf8(s){const a=[];for(const c of s){const n=c.codePointAt(0);if(n<128)a.push(n);else if(n<2048)a.push(192|(n>>>6),128|(n&63));else if(n<65536)a.push(224|(n>>>12),128|((n>>>6)&63),128|(n&63));else a.push(240|(n>>>18),128|((n>>>12)&63),128|((n>>>6)&63),128|(n&63));}return a;}
  function sha1(s){const b=utf8(s),n=b.length;b.push(128);while(b.length%64!==56)b.push(0);const bit=n*8;for(let i=7;i>=0;i--)b.push(Math.floor(bit/2**(i*8))&255);let a0=0x67452301,b0=0xefcdab89,c0=0x98badcfe,d0=0x10325476,e0=0xc3d2e1f0;const rol=(x,n)=>(x<<n)|(x>>>(32-n));for(let o=0;o<b.length;o+=64){const w=[];for(let j=0;j<16;j++)w[j]=(b[o+4*j]<<24)|(b[o+4*j+1]<<16)|(b[o+4*j+2]<<8)|b[o+4*j+3];for(let j=16;j<80;j++)w[j]=rol(w[j-3]^w[j-8]^w[j-14]^w[j-16],1);let a=a0,c=c0,d=d0,e=e0,bb=b0;for(let j=0;j<80;j++){const f=j<20?(bb&c)|(~bb&d):j<40?bb^c^d:j<60?(bb&c)|(bb&d)|(c&d):bb^c^d;const k=j<20?0x5a827999:j<40?0x6ed9eba1:j<60?0x8f1bbcdc:0xca62c1d6;const t=(rol(a,5)+f+e+k+w[j])|0;e=d;d=c;c=rol(bb,30);bb=a;a=t;}a0=(a0+a)|0;b0=(b0+bb)|0;c0=(c0+c)|0;d0=(d0+d)|0;e0=(e0+e)|0;}return[a0,b0,c0,d0,e0].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}
  function pin(s){const p=sha256(s);return {...p,git_blob:sha1("blob "+p.bytes+"\0"+s)};}
  function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
  function compact(s){return s.replace(/\s+/g,"");}
  function occurrences(s,t){return s.split(t).length-1;}
  function replaceOne(scope,s,a,b){check(scope,"unique patch origin "+sha256(a).sha256.slice(0,12),occurrences(s,a)===1);return s.replace(a,b);}
  function declarations(s) {
    const matches=[...s.matchAll(/^(private\s+)?(theorem|def)\s+([A-Za-z0-9_'.]+)/gm)], out={};
    for(let n=0;n<matches.length;n++){
      const m=matches[n],start=m.index,limit=n+1<matches.length?matches[n+1].index:s.length;
      let end=limit;const tail=s.slice(start,limit),mark=tail.search(/^#print axioms|^end /m);if(mark>=0)end=start+mark;
      const text=s.slice(start,end).trimEnd()+"\n";let depth=0,eq=-1;
      for(let i=m[0].length;i<text.length;i++){const c=text[i];if("([{".includes(c))depth++;else if(")]}".includes(c))depth--;if(depth===0&&text.slice(i,i+2)===":="&&(m[2]==="def"||/^:=\s*by\b/.test(text.slice(i)))){eq=i;break;}}
      if(eq<0)throw Error("No top-level assignment "+m[3]);
      out[m[3]]={name:m[3],kind:m[2],private:!!m[1],text,header:text.slice(0,eq).trimEnd(),body:text.slice(eq+2),start};
    }return out;
  }
  function args(header,name){
    let p=header.indexOf(name)+name.length,a=[];
    while(p<header.length){while(/\s/.test(header[p]||""))p++;if(!"({[".includes(header[p]||"\0"))break;const st=p,open=header[p],close={"(":")","{":"}","[":"]"}[open];let depth=0;do{const c=header[p++];if(c===open)depth++;else if(c===close)depth--;}while(depth&&p<header.length);const inner=header.slice(st+1,p-1),colon=inner.indexOf(":");if(colon<0)throw Error("Missing typed binder");a.push(...inner.slice(0,colon).trim().split(/\s+/));}
    return a;
  }
  const expectedInputs={
    packet:{git_blob:"da42fb9eb61c244f09ae6c365fac8a7198b20615",bytes:377996,sha256:"4ce21c606abbe2621e5d9c678e12280cf09e961e8ae6b73fdffd963ec830933d"},
    failures:{git_blob:"a5d869582988e6fd3a23dfa74b5039c9d41e2813",bytes:15408,sha256:"c587f7e369dcbde984ffa058b9af6467e71e2d2afe9d819494d37ba48d525b01"},
    oldFollowing:{git_blob:"0a94487c5fbf4744c667866f31b9cc08672f2fba",bytes:54632,sha256:"8fd5ebd4a9ddb903d297c85e771fb88462ed1979b2fba3c34e8c39993a48bafe"},
    oldTwelve:{git_blob:"7a293ab8838092894cbf72c483df6ee4827a35ce",bytes:12847,sha256:"542c416475f78a4429e1e13f96fbf44e81f9617f30fc846181e75ff23e5bc119"},
    followingReview:{git_blob:"943b35def62c55f9d46e83a750983f06a5947fd7",bytes:503604,sha256:"52502da5f148b0ddcf5979985fac0f4abcc0752ed450851ae965a22039ebcce4"},
    twelveReview:{git_blob:"67584642b97115985fa142d915b9b8758071f706",bytes:37409,sha256:"c032fb342b1659997f66a85529011ae4e08daa311c48fe1afa403753f1c84190"}
  };
  check("shared","exact six immutable text inputs",same(Object.keys(input).sort(),Object.keys(expectedInputs).sort()));
  for(const[k,v]of Object.entries(expectedInputs)){const q=pin(input[k]);for(const f of ["bytes","sha256","git_blob"])check("shared",k+" "+f,q[f]===v[f]);}
  const p=JSON.parse(input.packet),fail=JSON.parse(input.failures),priorF=JSON.parse(input.followingReview),priorT=JSON.parse(input.twelveReview);
  check("shared","source-only packet status",p.status==="SOURCE_ONLY_NATIVE_EXECUTION_PENDING"&&p.native_processes===0&&p.acceptance_credit===0);
  check("shared","original failure bundle binding",p.original_failure_bundle===expectedInputs.failures.git_blob&&fail.acceptance_credit===0);
  check("shared","exact four current files",same(Object.keys(p.files).sort(),["AncestorFollowingR1.lean.txt","AncestorFollowingAudit.lean.txt","TwelveImmediateSelectedR3.lean.txt","TwelveImmediateSelectedAudit.lean.txt"].sort()));
  for(const[k,v]of Object.entries(p.files)){const q=pin(v.content);for(const f of ["bytes","sha256","git_blob"])check(k.startsWith("Ancestor")?"following":"twelve",k+" "+f,q[f]===v[f]);}
  const fs=p.files["AncestorFollowingR1.lean.txt"].content,fa=p.files["AncestorFollowingAudit.lean.txt"].content,ts=p.files["TwelveImmediateSelectedR3.lean.txt"].content,ta=p.files["TwelveImmediateSelectedAudit.lean.txt"].content;
  const fd=declarations(fs),fo=declarations(input.oldFollowing),td=declarations(ts),to=declarations(input.oldTwelve);

  check("following","baseline full review status",priorF.status==="PASS_SOURCE_API_MATHEMATICS_STATIC_ONLY"&&priorF.check_count===257&&priorF.finding_count===17);
  check("twelve","baseline R2 strengthening review status",priorT.status==="PASS_SOURCE_API_MATHEMATICS_DELTA_STATIC_ONLY"&&priorT.check_count===54&&priorT.finding_count===10);
  check("twelve","baseline retains full R1 source authority",priorT.baseline_review.git_blob==="15409ef064c2bb5633119bdd65c46ad5a8199c3b");
  for(const [scope,old,current,audit,prior,dm,om] of [
    ["following",input.oldFollowing,fs,fa,priorF,fd,fo],
    ["twelve",input.oldTwelve,ts,ta,priorT,td,to]
  ]){
    const oldPin=pin(old),newPin=pin(current),auditPin=pin(audit);
    for(const f of ["bytes","sha256","git_blob"]){check(scope,"prior source "+f,oldPin[f]===prior.source[f]);check(scope,"unchanged full audit "+f,auditPin[f]===prior.audit[f]);}
    check(scope,"declaration inventory unchanged",same(Object.keys(dm),Object.keys(om)));
    check(scope,"imports unchanged",same(current.match(/^import .*$/gm),old.match(/^import .*$/gm)));
    check(scope,"open scopes unchanged",same(current.match(/^open .*$/gm),old.match(/^open .*$/gm)));
    check(scope,"options unchanged",same(current.match(/^set_option .*$/gm),old.match(/^set_option .*$/gm)));
    check(scope,"strict source options",current.includes("set_option autoImplicit false")&&current.includes("set_option Elab.async false")&&current.includes("set_option maxRecDepth 100000")&&current.includes("set_option maxHeartbeats 4000000"));
    check(scope,"no source holes or new axiom declaration",!/\b(?:sorry|admit|axiom|unsafe)\b/.test(current));
    for(const name of Object.keys(dm)){check(scope,"header unchanged "+name,dm[name].header===om[name].header);if(scope==="twelve"&&name!=="bounded_after_twelve_covered")check(scope,"complete unchanged declaration "+name,dm[name].text===om[name].text);}
    const publicNames=Object.keys(dm).filter(n=>dm[n].kind==="theorem"&&!dm[n].private);
    check(scope,"exact public endpoint order",same(publicNames,prior.full_endpoint_table.map(e=>e.name)));
    for(const e of prior.full_endpoint_table){
      check(scope,"complete public statement "+e.name,dm[e.name].header===e.complete_public_header);
      check(scope,"all public argument names "+e.name,same(args(dm[e.name].header,e.name),e.argument_names));
      check(scope,"public arity "+e.name,args(dm[e.name].header,e.name).length===e.argument_count);
      check(scope,"complete literal audit remains "+e.name,audit.includes(e.complete_literal_audit));
      check(scope,"fully qualified audit axiom target "+e.name,audit.includes("#print axioms "+e.fully_qualified_name));
    }
  }
  const fdelta=p.proof_deltas.following,tdelta=p.proof_deltas.twelve;
  check("following","exact two patch groups seven branches",fdelta.patches.length===2&&fdelta.changed_branches===7);
  let forward=input.oldFollowing;for(const patch of fdelta.patches)forward=replaceOne("following",forward,patch.before,patch.after);
  check("following","complete forward source exact",forward===fs);
  let inverse=fs;for(const patch of [...fdelta.patches].reverse())inverse=replaceOne("following",inverse,patch.after,patch.before);
  check("following","complete inverse source exact",inverse===input.oldFollowing);
  check("following","337 bytes proof-only growth",pin(fs).bytes-pin(input.oldFollowing).bytes===337);
  check("following","all unchanged definitions",fd.FirstMirroredAncestorProfile.text===fo.FirstMirroredAncestorProfile.text);
  const repairedCases=[["9","12","hUNine","h12a"],["9","12","hUNine","h12b"],["9","13","hUNine","h13"],["9","14","hUNine","h14"],["12","9","hUTwelve","h9"],["12","13","hUTwelve","h13"],["12","14","hUTwelve","h14"]];
  for(let i=0;i<repairedCases.length;i++){
    const [a,b,h,row]=repairedCases[i],line="have hBad : ("+a+" : Nat) = "+b+" := "+h+".symm.trans "+row+".1\n        cases hBad";
    check("following","typed impossible Nat equality "+i,fs.includes(line)&&Number(a)!==Number(b));
  }
  check("following","seven explicit equality eliminations",occurrences(fs,"cases hBad")-occurrences(input.oldFollowing,"cases hBad")===7);
  check("following","valid nine row preserved",fs.includes("rcases hCases with h9 | h12a | h12b | h13 | h14\n      · exact h9.2"));
  check("following","both valid twelve arms preserved",fs.includes("exact Or.inl ⟨h12a.2.1,h12a.2.2.2.2.1⟩")&&fs.includes("exact Or.inr ⟨h12b.2.1,h12b.2.2.2.2.2.2.2.2.1⟩"));
  check("following","same selected and pairCount retained",fs.includes("obtain ⟨hStrict,pairCount,hStop,hTerminal,hRoom⟩ := hOldSelected selected hSelectedExit")&&fs.includes("refine ⟨hStrict,pairCount,hStop,hTerminal,hRoom,?_⟩"));
  check("following","unchanged hNineRows subproof",fs.slice(fs.indexOf("    have hNineRows :"),fs.indexOf("    obtain ⟨hE10"))===input.oldFollowing.slice(input.oldFollowing.indexOf("    have hNineRows :"),input.oldFollowing.indexOf("    obtain ⟨hE10")));
  check("following","exact 13 original public premises",priorF.argument_counts[0]===13&&same(priorF.full_endpoint_table[0].argument_names,["t","d","L","hd","hL","hp","hcU","hcT","hcR","hcQ","hcS","hcZ","hpal"]));
  check("twelve","only scalar body forward replacement",replaceOne("twelve",input.oldTwelve,tdelta.before,tdelta.after)===ts);
  check("twelve","only scalar body inverse replacement",replaceOne("twelve",ts,tdelta.after,tdelta.before)===input.oldTwelve);
  check("twelve","836 bytes scalar-only growth",pin(ts).bytes-pin(input.oldTwelve).bytes===836);
  check("twelve","private scalar signature exact",td.bounded_after_twelve_covered.header===to.bounded_after_twelve_covered.header);
  check("twelve","full unchanged public tail",ts.slice(ts.indexOf("theorem physical_after_twelve_covered_point"))===input.oldTwelve.slice(input.oldTwelve.indexOf("theorem physical_after_twelve_covered_point")));
  check("twelve","point and alias arities 15/25",same(priorT.argument_counts,[15,25]));
  check("twelve","removed low-carry premise remains removed",!td.physical_twelve_alias_selected_exit.header.includes("(hELow"));
  const body=td.bounded_after_twelve_covered.body;
  const essential=[
    "have hxNine : x≤9 := by omega","have htNine : t≤9 := by omega","have htDiv : t/10=0 := by omega","have hrLinear : r=2*t+theta := by omega",
    "have hxNotNine : x≠9 := by","have hEtaZero : eta=0 := by omega","have htEqNine : t=9 := by omega","have hThetaZero : theta=0 := by omega","have hrEighteen : r=18 := by omega",
    "have hxEight : x≤8 := by omega","have hxDiv : (x+1)/10=0 := by omega","have htLinear : t=2*x+1+eta := by omega",
    "by_cases hrSmall : r≤9","have hrNine : r=9 := by omega","have hPhiOne : phi=1 := by omega",
    "have hzLinear : z+20=2*r+phi := by omega","rcases hz with hz9 | hz10 | hz11 | hz14"
  ];
  for(const line of essential)check("twelve","analytic proof step "+line,body.includes(line));
  check("twelve","no eta/theta/phi assignment case split",!/\brcases h(?:Eta|Theta|Phi)\b/.test(body));
  check("twelve","only original Q cover split",occurrences(body,"rcases hz with")===2);
  check("twelve","unchanged five literal target rows",td.TwelveSuccessorRows.text===to.TwelveSuccessorRows.text);

  const mathRows=[
    {branch:"r<=9",x:1,t:4,r:9,z:9,eta:1,theta:1,phi:1},
    {branch:"r>9,z=9",x:3,t:7,r:14,z:9,eta:0,theta:0,phi:1},
    {branch:"r>9,z=10",x:3,t:7,r:15,z:10,eta:0,theta:1,phi:0},
    {branch:"r>9,z=11",x:3,t:7,r:15,z:11,eta:0,theta:1,phi:1},
    {branch:"r>9,z=14",x:3,t:8,r:17,z:14,eta:1,theta:1,phi:0}
  ];
  check("twelve","x=9 contradiction interval",2*18-20===16&&2*18+1-20===17&&Math.max(9,10,11,14)<16);
  for(const row of mathRows){
    const {x,t,r,z,eta,theta,phi}=row;
    const lo=Math.ceil((r-5)/4),hi=Math.floor((r-2)/4),residue=r-4*x-2;
    check("twelve","unique integer x from affine interval "+row.branch,lo===x&&hi===x,{r,offset:[2,5],x_interval:[lo,hi]});
    check("twelve","unique binary eta theta "+row.branch,Math.floor(residue/2)===eta&&residue%2===theta&&eta<=1&&theta<=1);
    check("twelve","linear t and r identities "+row.branch,t===2*x+1+eta&&r===2*t+theta);
    check("twelve","all original quotient balances "+row.branch,
      Math.floor((x+eta)/10)===0&&Math.floor((t+theta)/10)===0&&Math.floor((r+phi)/10)===1&&
      t+10*Math.floor((x+1)/10)===2*x+1+eta&&r+10*Math.floor(t/10)===2*t+theta&&
      z+10*(Math.floor(r/10)+1)===2*r+phi);
    if(r>9)check("twelve","unique r phi by binary parity "+row.branch,r===Math.floor((z+20)/2)&&phi===(z+20)%2);
  }
  check("twelve","five source rows match analytic branches",mathRows.every(({x,t,r,z,eta,theta,phi})=>compact(td.TwelveSuccessorRows.body).includes("(x="+x+"∧t="+t+"∧r="+r+"∧z="+z+"∧eta="+eta+"∧theta="+theta+"∧phi="+phi+")")));
  const failures={};
  for(const [scope,module,delta,old,audit]of[
    ["following",priorF.module,fdelta,input.oldFollowing,fa],
    ["twelve",priorT.module,tdelta,input.oldTwelve,ta]
  ]){
    const found=fail.records.filter(r=>r.result.module===module);
    check(scope,"exact one preserved original failure",found.length===1);
    const r=found[0],st=r.result.stages[0];
    check(scope,"whole failure result equals packet record",same(r.result,delta.original_failure));
    check(scope,"only original compile attempted",r.result.native_processes===1&&r.result.old_native===0&&r.result.stages.length===1&&st.stage==="compile"&&st.status==="FAIL"&&r.result.status==="FAILED");
    check(scope,"old source and full audit failure binding",st.source_sha256===pin(old).sha256&&r.result.source_sha256===pin(old).sha256&&st.audit_source_sha256===pin(audit).sha256&&r.result.audit_sha256===pin(audit).sha256);
    check(scope,"complete original log pin",pin(r.raw_log.text).bytes===r.raw_log.bytes&&pin(r.raw_log.text).sha256===st.log_sha256);
    check(scope,"original resource limits unchanged",same(st.limits,{memory_bytes:8589934592,cpu_seconds:1200,wall_seconds:1200})&&st.LEAN_NUM_THREADS==="1");
    check(scope,"strict original command",st.command.includes("-DwarningAsError=true")&&st.command.includes("-j1")&&st.command[0]==="/workspace/scratch/ab208c869d0b/runtime_recovery/runtime36/lean4/bin/lean");
    check(scope,"no acceptance or axiom success inferred",r.result.acceptance_credit===0&&r.result.axioms===null);
    failures[scope]={result:r.result,raw_log_pin:pin(r.raw_log.text),raw_log_path:r.raw_log.path};
    if(scope==="following"){
      const positions=[...r.raw_log.text.matchAll(/\.lean:(\d+):(\d+): error: omega could not prove the goal:/g)].map(m=>[Number(m[1]),Number(m[2])]);
      check(scope,"seven exact recorded failure positions",same(positions,[[1070,29],[1071,29],[1072,28],[1073,28],[1095,27],[1098,28],[1099,28]]));
      for(const [line]of positions)check(scope,"recorded line is replaced omega "+line,input.oldFollowing.split("\n")[line-1].includes("omega"));
      check(scope,"failed elaboration sorryAx retained only as original failure",r.raw_log.text.includes("sorryAx")&&!fs.includes("sorryAx"));
      failures[scope].failure_positions=positions;
    }else{
      check(scope,"exact empty-log exit minus nine preserved",st.exit_code===-9&&r.raw_log.text===""&&st.seconds===37.34896525199838);
      check(scope,"failure cause remains undetermined",delta.failure_cause==="undetermined: exit -9 and empty original log");
    }
  }
  const fFindings=[
    "The exact current Following source differs from its reviewed predecessor only in seven impossible-branch proof terms grouped into two reversible edits.",
    "All thirteen original public arguments, the complete public conclusion, all definitions and the 286933-byte literal full audit are unchanged.",
    "The current guards hUNine and hUTwelve prove the same U value equals 9 or 12. Symmetry followed by transitivity produces the explicitly typed impossible Nat numeral equalities.",
    "Each of the seven resulting unequal numeral equalities is eliminated by cases; both valid U12 ancestor alternatives and the valid U9 ancestor alternative remain unchanged.",
    "The original paired count, selected position, parent profile, strong room and all existing accepted supplier applications are retained without witness replacement.",
    "The untouched hNineRows branch proof remains historical source; this review does not assign independent native success to any subproof.",
    "The original seven omega errors and the failed-elaboration sorryAx output remain preserved as failure evidence. No object or successful axiom audit is inferred.",
    "The prior full 257-check/17-finding review is reused only for unchanged bytes. Current source bindings are distinct.",
    "Only cloud JavaScript data/source review ran. Lean elaboration, kernel replay, resource improvement and current native acceptance remain pending."
  ];
  const tFindings=[
    "The only U12 source change replaces the proof of private bounded_after_twelve_covered. Its signature, all other declarations, both public proof bodies and the complete 4840-byte audit are byte-identical.",
    "The zero reflected quotients and nonnegative bits give x<=9 and t<=9; hence t/10=0 and r=2*t+theta.",
    "If x=9, the first quotient forces eta=0 and the first balance gives t=9; the second quotient forces theta=0, so r=18. The final balance gives z in [16,17], disjoint from the four retained covered values.",
    "Thus x<=8 and (x+1)/10=0; t=2*x+1+eta and r=4*x+2+2*eta+theta. These are the linear identities used by the shortened branches.",
    "For r<=9 the reflected one-bit equation forces r=9 and phi=1. The affine interval fixes x=1, eta=theta=1, t=4 and z=9.",
    "For r>9 the unchanged r<=18 bound gives r/10=1. Each existing Q case fixes r and phi by parity; the affine interval and binary residue then produce exactly the four stated remaining rows.",
    "The arithmetic certificate checks these five already-specified branch conclusions and universal interval/parity reductions. It performs no search over scalar assignments.",
    "The public point retains all actual carry equations and widths. The physical selected-exit theorem retains the same selected witness, strong room, all Q10/Q11/Q14 equality alternatives and the previously reviewed removal of hELow.",
    "The original compile exit -9, 37.34896525199838 seconds and empty log remain unchanged. Its cause is undetermined; this review does not identify OOM, timeout or a failing declaration.",
    "The original 4M heartbeats, 8GiB memory, 1200-second CPU/wall limits and one-thread policy are unchanged. No performance claim is made.",
    "The prior full-source and R2 strengthening reviews remain separate historical authorities. The current R3 source is source-reviewed only until a genuine native result."
  ];
  const common={reviewer:"verification_route",source_author:"root",packet:expectedInputs.packet,original_failure_bundle:expectedInputs.failures,source_correction_required:false,execution:{pure_cloud_javascript:true,python:false,host_probe:false,new_native:0,old_native:0,provider_original_reads:0,binary_reads:0,ref_changes:0,acceptance_credit:0,scalar_assignment_search:false}};
  function report(scope,source,audit,prior,findings,delta){
    return {schema:"p196-independent-offline-proof-repair-review-v1",status:"PASS_SOURCE_API_MATHEMATICS_DELTA_STATIC_ONLY",...common,module:prior.module,source:pin(source),audit:pin(audit),baseline_review:expectedInputs[scope==="following"?"followingReview":"twelveReview"],full_endpoint_count:prior.full_endpoint_count,argument_counts:prior.argument_counts,check_count:per[scope].length,checks:per[scope],shared_input_check_count:checks.filter(x=>x.scope==="shared").length,finding_count:findings.length,findings,full_endpoint_table:prior.full_endpoint_table.map(e=>({name:e.name,fully_qualified_name:e.fully_qualified_name,argument_names:e.argument_names,argument_count:e.argument_count,complete_public_header:e.complete_public_header,complete_literal_audit_pin:pin(e.complete_literal_audit),full_audit_file_pin:pin(audit)})),exact_proof_delta:delta,original_failure:failures[scope],analytical_rows:scope==="twelve"?mathRows:undefined};
  }
  return {schema:"p196-independent-following-r1-u12-r3-review-batch-v1",status:"PASS",inputs:expectedInputs,shared_checks:checks.filter(x=>x.scope==="shared"),following:report("following",fs,fa,priorF,fFindings,fdelta.patches),twelve:report("twelve",ts,ta,priorT,tFindings,{private_theorem:tdelta.private_theorem,before:tdelta.before,after:tdelta.after}),total_checks:checks.length,findings:fFindings.length+tFindings.length,execution:common.execution};
}
;
return function reviewOfflineProofRepairs(input){return review(input,sha256);};
})()
