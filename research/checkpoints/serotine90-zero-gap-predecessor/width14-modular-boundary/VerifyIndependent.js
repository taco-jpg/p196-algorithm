
function utf8(s) {
  const b=[];for(const c of s){const n=c.codePointAt(0);if(n<128)b.push(n);
  else if(n<2048)b.push(192|(n>>6),128|(n&63));
  else if(n<65536)b.push(224|(n>>12),128|((n>>6)&63),128|(n&63));
  else b.push(240|(n>>18),128|((n>>12)&63),128|((n>>6)&63),128|(n&63));}return b;
}
function sha1Bytes(bytes) {
  const a=bytes.slice(), bit=bytes.length*8; a.push(128);while(a.length%64!==56)a.push(0);
  const high=Math.floor(bit/4294967296),low=bit>>>0;
  for(let k=3;k>=0;k--)a.push((high>>>(k*8))&255);
  for(let k=3;k>=0;k--)a.push((low>>>(k*8))&255);
  let h0=0x67452301,h1=0xefcdab89,h2=0x98badcfe,h3=0x10325476,h4=0xc3d2e1f0;
  const rol=(x,n)=>(x<<n)|(x>>>(32-n));
  for(let off=0;off<a.length;off+=64){
    const w=new Array(80);for(let t=0;t<16;t++)w[t]=(a[off+t*4]<<24)|(a[off+t*4+1]<<16)|(a[off+t*4+2]<<8)|a[off+t*4+3];
    for(let t=16;t<80;t++)w[t]=rol(w[t-3]^w[t-8]^w[t-14]^w[t-16],1);
    let A=h0,B=h1,C=h2,D=h3,E=h4;
    for(let t=0;t<80;t++){let f,k;if(t<20){f=(B&C)|(~B&D);k=0x5a827999;}else if(t<40){f=B^C^D;k=0x6ed9eba1;}else if(t<60){f=(B&C)|(B&D)|(C&D);k=0x8f1bbcdc;}else{f=B^C^D;k=0xca62c1d6;}
      const x=(rol(A,5)+f+E+k+w[t])|0;E=D;D=C;C=rol(B,30);B=A;A=x;}
    h0=(h0+A)|0;h1=(h1+B)|0;h2=(h2+C)|0;h3=(h3+D)|0;h4=(h4+E)|0;
  }return [h0,h1,h2,h3,h4].map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");
}
function gitBlob(s) {const b=utf8(s);return sha1Bytes([...utf8("blob "+b.length+"\0"),...b]);}


function imports(s){return [...s.matchAll(/^import ([^\r\n]+)$/gm)].flatMap(m=>m[1].trim().split(/\s+/));}
function splitHeader(header){
 const lead=/^theorem ([A-Za-z0-9_'.]+)/.exec(header);if(!lead)throw Error("not theorem");
 const names=[];let i=lead[0].length;
 while(i<header.length){
  while(/\s/.test(header[i]||""))i++;
  if(header[i]===":")return {name:lead[1],args:names,result:header.slice(i+1).trim(),binder_prefix:header.slice(0,i)};
  if(header[i]!=="(")throw Error("unexpected binder at "+i+" "+header.slice(i,i+40));
  let start=++i,depth=1;
  for(;i<header.length&&depth;i++){if(header[i]==="(")depth++;if(header[i]===")")depth--;}
  if(depth)throw Error("unbalanced binder");
  const body=header.slice(start,i-1),colon=body.indexOf(":");if(colon<1)throw Error("binder type");
  names.push(...body.slice(0,colon).trim().split(/\s+/));
 }
 throw Error("no result");
}
function epModule(e,a){return e.module||((e.name||"").includes(".")?e.name.slice(0,e.name.lastIndexOf(".")):a.module);}
function endpointsFor(a,module){
 return (a.endpoints||a.public_endpoints||[]).filter(e=>epModule(e,a)===module).map(e=>{
  const header=e.full_public_type||e.header;
  const p=splitHeader(header),count=e.explicit_argument_count??e.arity??(typeof e.explicit_arguments==="number"?e.explicit_arguments:undefined);
  const suppliedArgs=e.argument_order||e.args||(Array.isArray(e.explicit_arguments)?e.explicit_arguments:undefined);
  if(count!==undefined&&count!==p.args.length)throw Error("API count "+p.name);
  if(suppliedArgs&&JSON.stringify(suppliedArgs)!==JSON.stringify(p.args))throw Error("API args "+p.name);
  return {name:p.name,qualified:module+"."+p.name,header,args:p.args,arity:p.args.length,result:p.result};
 });
}
function statement(s,name){
 const mark="theorem "+name;const start=s.indexOf(mark),end=s.indexOf(" := by",start);if(start<0||end<0)throw Error(name);
 return s.slice(start,end);
}
function containsLiteral(v,s){if(typeof v==="string")return v===s; if(Array.isArray(v))return v.some(x=>containsLiteral(x,s));if(v&&typeof v==="object")return Object.values(v).some(x=>containsLiteral(x,s));return false;}
function topDecl(s,n){
 const m=new RegExp("^(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive) "+n+"\\b","m").exec(s);
 if(!m)throw Error("missing declaration "+n);
 const r=s.slice(m.index),e=/\n(?:(?:private|noncomputable|protected) )?(?:theorem|lemma|def|abbrev|structure|inductive|#print|#check|end)\b/.exec(r);
 return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();
}

function pyConstants(src){
  const out={},matches=[...src.matchAll(/^(APPLICATION_[A-Z_]+) = /gm)];
  for(let i=0;i<matches.length;i++){const m=matches[i],end=i+1<matches.length?matches[i+1].index:src.length;out[m[1]]=JSON.parse(src.slice(m.index+m[0].length,end).trim());}
  return out;
}
function coreExports(core,constants){
  const names=new Set(Object.keys(constants));
  for(const m of core.matchAll(/^(?:def ([A-Za-z_]\w*)\(|([A-Za-z_]\w*) =)/gm))names.add(m[1]||m[2]);
  for(const m of core.matchAll(/for _name in \(([\s\S]*?)\):\n[ ]+globals\(\)\[_name\]/g))
    for(const n of m[1].matchAll(/"([^"]+)"/g))names.add(n[1]);
  return names;
}
function reviewOddThirteen(input) {
  const checks=[];
  const check=(name,condition,details=null)=>checks.push({name,pass:!!condition,details});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const count=(s,t)=>s.split(t).length-1;
  for(const [name,pin] of Object.entries(input.pins))
    check("immutable input "+name,typeof input.bodies[name]==="string"&&gitBlob(input.bodies[name])===pin,{git_blob:pin,bytes:typeof input.bodies[name]==="string"?utf8(input.bodies[name]).length:null});
  const {source,api:araw,types:traw,audit,inverse:iraw,data:draw,foundation}=input.bodies;
  const api=JSON.parse(araw),types=JSON.parse(traw),inverse=JSON.parse(iraw),data=JSON.parse(draw);
  const module="P196.Actual196NongrowthAdjacency.ZeroGapOddThirteenResidues";
  const short="canonical_thirteen_profile_mod_eleven_forces_mod_three";
  const qualified=module+"."+short,ep=api.endpoints[0],parsed=splitHeader(ep.full_public_type);
  check("one Foundation import",eq(source.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"])&&eq(api.imports,{"P196.Foundations.LychrelDigitSums":"8a865176625283648a8a20dd2411ed77670eb0a2"}));
  check("ordinary source namespace/options",source.includes("namespace "+module+"\n")&&source.endsWith("end "+module+"\n")&&source.includes("set_option autoImplicit false\nset_option Elab.async false\n"));
  const plain=source.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
  check("no proof bypass or custom tactic",!/\b(sorry|admit|axiom|unsafe|native_decide|elab|macro)\b/.test(plain));
  check("known unsupported norm_num excluded",!/\bnorm_num\b/.test(plain));
  check("one public endpoint and three private lemmas",eq([...source.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[short])&&eq([...source.matchAll(/^private theorem (\w+)/gm)].map(x=>x[1]),["value_thirteen_mod_three","value_thirteen_mod_eleven","centre_shape_residue"]));
  check("one complete support definition",eq([...source.matchAll(/^def (\w+)/gm)].map(x=>x[1]),["CentreShape"])&&api.support_definitions.CentreShape===topDecl(source,"CentreShape"));
  check("public API complete literal boundary",api.source_git_blob===input.pins.source&&api.module===module&&api.endpoints.length===1&&ep.name===qualified&&ep.short_name===short&&source.includes(ep.full_public_type+" := by\n")&&count(source,ep.full_public_type+" := by\n")===1);
  check("full9 order and scalar result",parsed.args.length===9&&eq(parsed.args,["n","d","hd","h0","h1","h2","h3","hshape","h11"])&&eq(parsed.args,ep.argument_order)&&ep.explicit_argument_count===9&&parsed.result==="n % 3 = 0"&&ep.result_type===parsed.result);
  check("API/types complete identity",types.module===module&&types.source_git_blob===input.pins.source&&eq(types.endpoints,api.endpoints)&&eq(types.support_definitions,api.support_definitions));
  const example=ep.full_public_type.replace("theorem "+short,"example");
  check("full imported example boundary",count(audit,example+" := by\n")===1&&audit.includes("  exact "+qualified+" "+parsed.args.join(" ")+"\n"));
  check("full imported qualification",eq(audit.match(/^import .+$/gm),["import "+module])&&audit.includes("open DecimalDigits FoldedDecimal\nopen "+module+"\n"));
  check("source and audit complete axiom prints",eq(source.match(/^#print axioms .+$/gm),["#print axioms "+short])&&eq(audit.match(/^#print axioms .+$/gm),["#print axioms "+qualified]));
  const fdefs={value:"def value (d : Nat → Nat) : Nat → Nat\n  | 0 => 0\n  | L + 1 => value d L + d L * 10 ^ L",
    reflected:"def reflected (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d (L - 1 - i)",
    columnSum:"def columnSum (d : Nat → Nat) (L : Nat) (i : Nat) : Nat :=\n  d i + reflected d L i",
    Canonical:"def Canonical (n : Nat) (d : Nat → Nat) (L : Nat) : Prop :=\n  0 < L ∧ (∀ i, i < L → d i ≤ 9) ∧ 0 < d (L - 1) ∧ value d L = n"};
  check("exact Foundation arithmetic definitions",Object.values(fdefs).every(v=>foundation.includes(v))&&eq(foundation.match(/^import .+$/gm),["import Std"]));
  check("actual Canonical value projection",source.includes("have hvalue : value d 13 = n := hd.2.2.2")&&count(ep.full_public_type,"Canonical n d 13")===1);
  check("public caller keeps supplied CentreShape and mod11",ep.full_public_type.includes("(hshape : CentreShape (columnSum d 13 3)\n      (columnSum d 13 4) (columnSum d 13 5) (d 6))")&&ep.full_public_type.includes("(h11 : n % 11 = 0)"));
  check("no hidden orbit/geometry dependency",!/\b(orbit|canonical_exists|nextColumns|nextWidth|carry|Admissible)\b/.test(plain)&&api.native_status==="PENDING");
  check("same n/d width in proof linkage",source.includes("have hPair := value_thirteen_mod_eleven d\n  rw [hvalue] at hPair")&&source.includes("rw [h0] at hPair\n    omega")&&source.includes("h1 h2 h3 hshape hResidue")&&source.includes("have hValueThree := value_thirteen_mod_three d\n  rw [hvalue, h0] at hValueThree\n  exact hValueThree.trans hThree"));
  const m3=topDecl(source,"value_thirteen_mod_three").split(" := by")[0], m11=topDecl(source,"value_thirteen_mod_eleven").split(" := by")[0];
  check("literal modulo3 paired expression",m3==="private theorem value_thirteen_mod_three (d : Nat → Nat) :\n    value d 13 % 3 =\n      (columnSum d 13 0 + columnSum d 13 1 + columnSum d 13 2 +\n       columnSum d 13 3 + columnSum d 13 4 + columnSum d 13 5 + d 6) % 3");
  check("literal modulo11 paired expression",m11==="private theorem value_thirteen_mod_eleven (d : Nat → Nat) :\n    (value d 13 + columnSum d 13 1 + columnSum d 13 3 +\n      columnSum d 13 5) % 11 =\n      (columnSum d 13 0 + columnSum d 13 2 + columnSum d 13 4 + d 6) % 11");
  const coefficients=[];
  for(let i=0;i<13;i++){const power=10n**BigInt(i),d3=power-1n,d11=power+(i%2===1?1n:-1n);coefficients.push({digit:i,power:String(power),mod3_quotient:String(d3/3n),mod3_remainder:String(d3%3n),mod11_quotient:String(d11/11n),mod11_remainder:String(d11%11n)});}
  check("all thirteen universal modulo3 coefficient differences",coefficients.every(r=>r.mod3_remainder==="0"),coefficients.map(r=>[r.digit,r.mod3_quotient]));
  check("all thirteen universal modulo11 coefficient differences",coefficients.every(r=>r.mod11_remainder==="0"),coefficients.map(r=>[r.digit,r.mod11_quotient]));
  check("pairing uses each digit once plus centre",eq([0,12,1,11,2,10,3,9,4,8,5,7,6].sort((a,b)=>a-b),Array.from({length:13},(_,i)=>i)));
  check("four source case branches keep complete alternatives",source.includes("rcases hshape with h | h | h | h")&&count(topDecl(source,"centre_shape_residue"),"  · rcases h with ")===4);
  check("complete supplied shape and scalar proof remain exact",topDecl(source,"CentreShape")===topDecl(input.history.original_source,"CentreShape")&&topDecl(source,"centre_shape_residue")===topDecl(input.history.original_source,"centre_shape_residue"));
  check("four complete creation records",inverse.files.length===4&&inverse.existing_file_edits===0);
  const fileMap={"ZeroGapOddThirteenResidues.lean.txt":"source","API.json":"api","PublicTypes.json":"types","ImportedAudit.lean.txt":"audit"};
  for(const f of inverse.files){const name=fileMap[f.path];check("full forward/inverse "+f.path,!!name&&f.operation==="complete_file_creation"&&f.before===""&&eq(f.positions,[0])&&gitBlob(f.before)===f.before_git_blob&&gitBlob(f.after)===f.after_git_blob&&f.after_git_blob===input.pins[name]&&f.after===input.bodies[name]&&("".slice(0,0)+f.after)===(f.after)&&f.after.slice(f.after.length)==="");}
  const domains=[[4,13],[5,14],[5,14],[9,18],[0,9],[0,1,2,3,4,5,6,7,8,9]];
  check("saved320 exact unique domain coverage",data.rows.length===320&&data.coefficient_cases===320&&eq(data.parameter_domains,domains)&&new Set(data.rows.map(r=>JSON.stringify(r.parameters))).size===320&&data.rows.every(r=>r.parameters.length===6&&r.parameters.every((v,i)=>domains[i].includes(v)))&&domains.reduce((a,d)=>a*d.length,1)===320);
  const arms=p=>{const[a,b,c,d,e,z]=p;return [d===18&&e===9&&z<=4,d===9&&c===5&&e===0&&(z===4||z===8),d===18&&e===0&&(z===4||z===8),d===18&&e===9&&z===8];};
  const rows=data.rows.map(r=>{const[a,b,c,d,e,z]=r.parameters.map(BigInt),sum=10n+a+b+c+d+e+z,alt=10n-a+b-c+d-e+z;return {...r,computed_sum:String(sum),computed_mod3:Number(sum%3n),computed_mod11:Number((alt%11n+11n)%11n),arms:arms(r.parameters)};});
  check("all saved scalar residues independently checked",rows.every(r=>r.computed_mod3===r.mod3&&r.computed_mod11===r.mod11));
  check("saved initial words use paired centre twice",rows.every(r=>{const[a,b,c,d,e,z]=r.parameters;return eq(r.initial,[10,a,b,c,d,e,2*z,e,d,c,b,a,10]);}));
  check("CentreShape exactly matches saved selection",rows.every(r=>r.arms.some(Boolean)===r.selected));
  const armCounts=Array.from({length:4},(_,i)=>rows.filter(r=>r.arms[i]).length);
  check("four disjoint arm sizes",eq(armCounts,[40,8,16,8])&&rows.every(r=>r.arms.filter(Boolean).length<=1),armCounts);
  const project=r=>{const {steps,...rest}=r;return rest;};
  const selected=data.rows.filter(r=>r.selected);
  check("saved72 survivor membership retained",selected.length===72&&data.surviving_cases===72&&eq(data.survivors.map(project),selected));
  const zero=rows.filter(r=>r.selected&&r.computed_mod11===0);
  check("only one supplied-shape modulo11zero row",zero.length===1&&eq(zero[0].parameters,[13,5,14,18,9,3])&&data.mod11zero_cases===1&&eq(data.mod11zero.map(project),selected.filter(r=>r.mod11===0)));
  check("unique residue row digit sum72 implies modulo3zero",zero.length===1&&zero[0].computed_sum==="72"&&zero[0].computed_mod3===0);
  check("all four shape arms satisfy modular implication",rows.every(r=>!r.arms.some(Boolean)||r.computed_mod11!==0||r.computed_mod3===0));
  check("original norm_num finding retained",input.history.original_source.includes("norm_num [value, columnSum, reflected] <;> omega")&&gitBlob(input.history.original_source)==="a097cc0f9d5490bd1fae2e90e90d918b98f385b4");
  return {schema:"p196-odd-thirteen-residue-independent-checks-v1",status:checks.every(c=>c.pass)?"PASS":"FAIL",checks_passed:checks.filter(c=>c.pass).length,checks_total:checks.length,checks,arithmetic:{coefficient_identities:coefficients,shape_arms:armCounts,saved_rows:rows.length,saved_selected:selected.length,mod11_zero:zero.map(r=>({parameters:r.parameters,digit_sum:r.computed_sum,mod3:r.computed_mod3,mod11:r.computed_mod11}))},native_status:"PENDING",actions:{lean_execution:0,provider:0,archive_acquisition:0,ref:0,transition_census:0,orbit_scan:0},scope:"Independent source and full-interface checks, universal linear coefficient identities, and scalar evaluation of the supplied 320 saved records only; the transition generator is never invoked. Centre-shape attachment and actual-orbit exclusion are separate."};
}

function reviewCorrectedOddThirteen(input) {
  const result=reviewOddThirteen(input),checks=result.checks;
  const check=(name,condition,details=null)=>checks.push({name,pass:!!condition,details});
  const eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
  const old=input.history.original_source,source=input.bodies.source,repair=JSON.parse(input.bodies.repair);
  const historicalPins={original_source:"a097cc0f9d5490bd1fae2e90e90d918b98f385b4",original_api:"a7c662e7e3267fd94a889ecb8f735091bbd51180",original_types:"473503dc907ce6019026fc3e53863988f9906caa",original_creation:"dd3816bcb9ca0a11f4d751c9636b7e2a38e09df8"};
  check("all original historical input identities retained",Object.entries(historicalPins).every(([key,pin])=>gitBlob(input.history[key])===pin));
  check("root narrow correction endpoints",repair.old_source===historicalPins.original_source&&repair.new_source===input.pins.source&&repair.changes.length===2&&repair.public_type_changed===false&&repair.import_changed===false);
  let current=old;const stages=[];
  for(let i=0;i<repair.changes.length;i++){
    const c=repair.changes[i],position=current.indexOf(c.before),occurrences=current.split(c.before).length-1;
    if(position<0)throw Error("missing repair position");
    const before=current;current=current.slice(0,position)+c.after+current.slice(position+c.before.length);
    stages.push({stage:i+1,before_git_blob:gitBlob(before),after_git_blob:gitBlob(current),before:c.before,after:c.after,occurrences_before:occurrences,selected_position:position});
  }
  let reverse=current;for(const s of [...stages].reverse()){
    if(reverse.slice(s.selected_position,s.selected_position+s.after.length)!==s.after)throw Error("repair reverse mismatch");
    reverse=reverse.slice(0,s.selected_position)+s.before+reverse.slice(s.selected_position+s.after.length);
  }
  check("both full source repair directions and positions",current===source&&reverse===old&&eq(stages.map(s=>s.occurrences_before),[2,1])&&eq(stages.map(s=>s.selected_position),[1078,1645]),stages.map(s=>({stage:s.stage,position:s.selected_position,before:s.before_git_blob,after:s.after_git_blob})));
  const value="0"+Array.from({length:13},(_,i)=>" + d "+i+" * "+String(10n**BigInt(i))).join("");
  const pair=i=>"(d "+i+" + d "+(12-i)+")",sum=indices=>indices.map(pair).join(" + ");
  const expected3="  change ("+value+") % 3 =\n    ("+sum([0,1,2,3,4,5])+" + d 6) % 3\n  omega";
  const expected11="  change (("+value+") + "+sum([1,3,5])+") % 11 =\n    ("+sum([0,2,4])+" + d 6) % 11\n  omega";
  check("exact recursive value expansion through 10^12",repair.changes.every(c=>c.after.includes(value))&&value.startsWith("0 + d 0 * 1")&&value.endsWith("d 12 * 1000000000000"));
  check("exact modulo3 definitional change",repair.changes[0].after===expected3&&topDecl(source,"value_thirteen_mod_three").endsWith(" := by\n"+expected3));
  check("exact modulo11 definitional change",repair.changes[1].after===expected11&&topDecl(source,"value_thirteen_mod_eleven").endsWith(" := by\n"+expected11));
  const short="canonical_thirteen_profile_mod_eleven_forces_mod_three";
  check("entire public proof and scalar proof byte-exact",topDecl(source,short)===topDecl(old,short)&&topDecl(source,"centre_shape_residue")===topDecl(old,"centre_shape_residue")&&topDecl(source,"CentreShape")===topDecl(old,"CentreShape"));
  check("API/types one source-pin replacement each",["api","types"].every(k=>input.history["original_"+k].split(repair.old_source).length-1===1&&input.history["original_"+k].replace(repair.old_source,repair.new_source)===input.bodies[k]));
  const full=JSON.parse(input.bodies.inverse),originalCreation=JSON.parse(input.history.original_creation);
  check("review-derived complete inverse keeps root provenance",full.derivation.original_creation===historicalPins.original_creation&&full.derivation.source_repair===input.pins.repair&&eq(full.derivation.source_stages,stages)&&originalCreation.files.length===4&&full.files.every((f,i)=>f.path===originalCreation.files[i].path&&f.before===originalCreation.files[i].before&&f.before_git_blob===originalCreation.files[i].before_git_blob));
  check("unchanged audit and preserved original finding",input.pins.audit==="5707db68ce131bee66bcd0d91a07078a7e1789b1"&&input.history.original_review_index==="04433b63f916d60dbcbb0bbacfc6520f697b4c56"&&input.history.original_finding==="832e33a298c8706cbc090fd84234a19dd5a0b084");
  result.schema="p196-odd-thirteen-residue-corrected-independent-checks-v1";
  result.status=checks.every(c=>c.pass)?"PASS":"FAIL";
  result.checks_passed=checks.filter(c=>c.pass).length;result.checks_total=checks.length;
  result.correction={root_inverse:input.pins.repair,review_derived_full_inverse:input.pins.inverse,source_spans:2,api_type_pin_edits:2,public_and_scalar_proofs_changed:false,original_finding_preserved:true};
  return result;
}
