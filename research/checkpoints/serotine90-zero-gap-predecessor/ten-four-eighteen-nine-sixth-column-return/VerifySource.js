(function(input){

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

const checks=[];
function check(name,ok,detail=null){if(!ok)throw Error(name);checks.push({name,pass:true,detail});}
function same(a,b){return JSON.stringify(a)===JSON.stringify(b);}
function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def) "+n+"\\b","m").exec(s);if(!m)throw Error("missing "+n);const r=s.slice(m.index),e=/\n(?:private theorem|theorem|def|#print|end)\b/.exec(r);return r.slice(0,e?e.index:r.length).replace(/\n\/--[\s\S]*$/,"").trimEnd();}
function verify(j){let count=0;for(const f of j.files){if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("endpoints "+f.filename);let s=f.before;for(const st of f.stages){if(gitBlob(s)!==st.before_git_blob)throw Error("before "+st.name);for(const p of [...st.spans].reverse()){if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("position "+st.name);s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);}if(gitBlob(s)!==st.after_git_blob)throw Error("after "+st.name);count++;}if(s!==f.after)throw Error("forward "+f.filename);for(const st of [...f.stages].reverse()){for(const p of [...st.spans].reverse()){const at=p.offset+st.spans.filter(x=>x.offset<p.offset).reduce((n,x)=>n+x.after.length-x.before.length,0);if(s.slice(at,at+p.after.length)!==p.after)throw Error("inverse "+st.name);s=s.slice(0,at)+p.before+s.slice(at+p.after.length);}if(gitBlob(s)!==st.before_git_blob)throw Error("inverse hash "+st.name);}if(s!==f.before)throw Error("whole inverse "+f.filename);}return count;}
function args(header){const out=[];let depth=0,start=0;for(let i=0;i<header.length;i++){if(header[i]==="("){if(depth===0)start=i+1;depth++;}else if(header[i]===")"){depth--;if(depth===0){const b=header.slice(start,i),c=b.indexOf(":");if(c>=0)out.push(...b.slice(0,c).trim().split(/\s+/));}}}return out;}
function balance(s){s=s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");const stack=[],pairs={")":"(","]":"[","}":"{","⟩":"⟨"};for(const c of s){if("([{⟨".includes(c))stack.push(c);else if(")]}⟩".includes(c)&&stack.pop()!==pairs[c])return false;}return stack.length===0;}

const s=input.generic,c=input.control,a=input.api,t=input.types;
const ge=a.endpoints[0],ce=a.endpoints.slice(1);
check("Exact generic identity",gitBlob(s)===a.sources[0].source_git_blob&&utf8(s).length===a.sources[0].utf8_bytes);
check("Exact control identity",gitBlob(c)===a.sources[1].source_git_blob&&utf8(c).length===a.sources[1].utf8_bytes);
check("Exact parent identity",gitBlob(input.parent)==="4975cb965943f3c305bd7b04fd1bb3029e382500");
check("Exact accepted Foundation identity",gitBlob(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
check("API serialization",same(JSON.parse(input.api_source),a));
check("Types serialization",same(JSON.parse(input.types_source),t));
check("Eight complete forward and inverse files",input.inverse.files.length===8&&verify(input.inverse)===9);
check("Generic imports exact",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),a.sources[0].imports));
check("Control is Foundation-only",same([...c.matchAll(/^import (.+)$/gm)].map(x=>x[1]),["P196.Foundations.LychrelDigitSums"]));
check("One generic public endpoint",same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[ge.short_name]));
check("Two closed control endpoints",same([...c.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),ce.map(x=>x.short_name)));
check("All literal full declaration boundaries",[ge,...ce].every((e,i)=>(i===0?s:c).split(e.full_public_type+" := by").length===2));
check("Full23 unchanged original inputs",ge.full_public_type.slice(ge.full_public_type.indexOf("\n"),ge.full_public_type.indexOf(" :\n"))===input.parent_header.slice(input.parent_header.indexOf("\n"),input.parent_header.indexOf(" :\n")));
check("Exact23 argument order",same(args(ge.full_public_type.slice(0,ge.full_public_type.indexOf(" :\n"))),ge.argument_order)&&ge.argument_order.length===23);
check("Both control headers explicitly closed",ce.every(e=>e.argument_order.length===0&&e.explicit_argument_count===0&&e.full_public_type.startsWith("theorem "+e.short_name+" :\n")));
check("Complete23/0/0 type record",same(t.explicit_argument_counts,[23,0,0])&&same(t.types,a.endpoints.map(e=>e.full_public_type))&&same(t.full_output_counts,[2,45,25]));
check("Full nonempty generic support definitions",Object.entries(a.full_support_definitions).every(([n,d])=>d.length>50&&decl(s,n)===d));
check("All10 nonempty complete control definitions",Object.keys(a.control_support_definitions).length===10&&Object.entries(a.control_support_definitions).every(([n,d])=>d.length>30&&decl(c,n)===d));
check("Entire prior result appears intact",ge.full_public_type.includes("("+a.retained_prior_full_result+")")&&a.retained_prior_type===input.parent_header);
check("Exact prior support definitions",same(a.retained_prior_support_definitions,input.parent_api.full_support_definitions)&&a.retained_raw_support_definitions===input.parent_api.retained_full_support_definitions);
check("One exact public parent call",s.split("  have hOld := four_incoming_ten_four_eighteen_nine_fifth_column_return\n").length===2);
check("Retained result returned whole",s.includes("have hRetained := hOld")&&s.includes("exact ⟨hRetained, hSplit⟩"));
check("SAME23 call arguments",s.includes("v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3"));
check("Exact local Foundation identity copy",decl(s,"late_column_facts")===decl(input.parent,"late_column_facts"));
check("Three active SAME sixth joins",["hvc","hcb","hba"].every(n=>s.includes("have "+n+"5 := "+n+" 5 (by omega)")));
check("Actual growing delayed index5",s.includes("folded_delay_update v V 4")&&s.includes("folded_emission_overflow v V 5")&&s.includes("change extended v V (V-5) = (v 4 + carry v (V-1-4)) % 10 at hd4"));
check("All low sixth recurrences normalized",["a","b","c"].every(q=>s.includes("change carry "+q+" 6 = ("+q+" 5 + carry "+q+" 5) / 10")));
check("All reflected next bounds normalized",[["a","A"],["b","B"],["c","C"]].every(([q,L])=>s.includes("change carry "+q+" ("+L+"-6) ≤ 1")));
check("All reflected next quotient equations normalized",[["a","A"],["b","B"],["c","C"]].every(([q,L])=>s.includes("change ("+q+" 5 + carry "+q+" ("+L+"-6)) / 10 = carry "+q+" ("+L+"-5)")));
check("Oldest next recurrence and quotient normalized",s.includes("change carry v 6 = (v 5 + carry v 5) / 10 at hl6eq")&&s.includes("change (v 5 + carry v (V-6)) / 10 = carry v (V-5) at ht5"));
check("All four actual reflected ports retained",["carry a (A-6) ≤ 1","carry b (B-6) ≤ 1","carry c (C-6) ≤ 1","carry v (V-6) ≤ 1"].every(x=>a.full_support_definitions.SixthColumnSplit.includes(x)));
check("Exact eight-arm formulas",a.full_support_definitions.SixthColumnSplit.includes("b 5 = 17 + carry c (C-6)")&&a.full_support_definitions.SixthColumnSplit.includes("a 5 = 14 + 2 * carry c (C-6) + carry b (B-6)"));
check("Nine-arm preserves all six new cuts",["carry a 6 = 0","carry b 6 = 0","carry c 6 = 1","carry a (A-6) = 1","carry b (B-6) = 1","carry c (C-6) = 0"].every(x=>a.full_support_definitions.SixthColumnSplit.includes(x)));
check("Oldest zero branch leaves final high free",a.full_support_definitions.OldestSixthNine.includes("(v 5 = 0 ∧ carry v 6 = 0 ∧ carry v (V-5) = 0)"));
check("Oldest nine branch retains both high1 cuts",a.full_support_definitions.OldestSixthNine.includes("(v 4 = 18 ∧ v 5 = 9 ∧ carry v 6 = 1 ∧\n    carry v (V-5) = 1 ∧ carry v (V-6) = 1)"));
check("Full generic audit boundary and call",input.generic_audit.includes(ge.full_public_type.replace("theorem "+ge.short_name,"example")+" := by")&&input.generic_audit.includes("exact "+ge.short_name+" "+ge.argument_order.join(" ")));
check("Both full closed imported audits",ce.every(e=>input.control_audit.includes(e.full_public_type.replace("theorem "+e.short_name,"example")+" := by")&&input.control_audit.includes("exact "+e.short_name)));
check("All three unspecialized @ checks",input.generic_audit.includes("#check @"+ge.name)&&ce.every(e=>input.control_audit.includes("#check @"+e.name)));
check("Exact source axiom print scopes",same([...s.matchAll(/^#print axioms (\w+)/gm)].map(x=>x[1]),[ge.short_name])&&same([...c.matchAll(/^#print axioms (\w+)/gm)].map(x=>x[1]),ce.map(x=>x.short_name)));
check("Finite canonical bridge uses all actual digits",c.includes("exact hDigits ⟨i, hi⟩")&&c.includes("have hValue : ∀ t : Fin 5,")&&c.includes("have hLead : ∀ t : Fin 5,"));
check("Full finite joins convert every bounded Nat index",["control","changed"].every(p=>decl(c,p+"_full_join").includes("intro r i hi")&&decl(c,p+"_full_join").includes("exact hFinite r ⟨i, hi⟩")));
check("Canonical admissibility and width reuse public APIs",c.includes("NormalizationBridge.canonical_admissible")&&c.includes("DecimalQuantitativeMass.decimalLength_of_canonical"));
check("All70 complete control field bindings",ce[0].constructor_bindings.length===45&&ce[1].constructor_bindings.length===25&&ce.every(e=>e.constructor_bindings.every((b,i)=>b.position===i+1&&e.full_public_type.includes(b.type))));
check("Both complete constructor proofs",ce.every(e=>c.includes("  exact ⟨"+e.constructor_bindings.map(x=>x.proof).join(",\n    ")+"⟩")));
check("Exact two specified arithmetic source identity",gitBlob(input.fixed_code)==="2a7f416ef14869cb735af50c2670904ec9083711");
check("Exact saved fixed data identity",gitBlob(input.fixed_data_source)==="832a096c0b98c415575573a94de730476cc15cfe");
const reproduced=(0,eval)(input.fixed_code)();
check("Complete fixed arithmetic reproduction",same(reproduced,input.fixed_data));
function values(name){return [...decl(c,name).matchAll(/\| ([0-4]) => ([0-9]+)/g)].map(x=>BigInt(x[2]));}
function rows(name){return [...decl(c,name).matchAll(/\| ([0-4]) => \[ ([0-9, ]*) \]/g)].map(x=>x[2].split(",").map(y=>Number(y.trim())));}
function actualRecords(p,record){
 const ns=values(p+"Value"),ds=rows(p+"Digits"),qs=rows(p+"Coefficients");
 if(ns.length!==5||ds.length!==5||qs.length!==5)return false;
 for(let r=0;r<5;r++){
  if(ns[r].toString()!==record.states[r].value||ds[r].at(-1)===0||ds[r].some(x=>x<0||x>9))return false;
  let value=0n,power=1n;for(const digit of ds[r]){value+=BigInt(digit)*power;power*=10n;}
  if(value!==ns[r]||ds[r].length!==(r===0?13:14))return false;
  const pairs=ds[r].map((x,i)=>x+ds[r][ds[r].length-1-i]);
  if(!same(pairs,qs[r])||!same(pairs,record.states[r].paired))return false;
  const carries=[0];for(const x of pairs)carries.push(Math.floor((x+carries.at(-1))/10));
  if(!same(carries,record.states[r].carries))return false;
  if(r<4){
   if(ns[r]+BigInt(ns[r].toString().split("").reverse().join(""))!==ns[r+1])return false;
   const output=pairs.map((x,i)=>(x+carries[i])%10);if(carries.at(-1)===1)output.push(1);
   const next=output.map((x,i)=>x+output[output.length-1-i]);
   if(!same(next,qs[r+1])||output.length!==ds[r+1].length||carries.at(-1)!==(r===0?1:0))return false;
  }
 }
 return true;
}
check("Independent original complete canonical/row/step arithmetic",actualRecords("control",input.fixed_data.original));
check("Independent specified changed complete canonical/row/step arithmetic",actualRecords("changed",input.fixed_data.specified));
const o=input.fixed_data.original,n=input.fixed_data.specified;
check("Exact specified seed difference",BigInt(n.seed)-BigInt(o.seed)===7n*10n**6n);
check("Original target104189 and residues",same(o.target_prefix,[10,4,18,9])&&o.states[0].mod11===4&&o.states[0].mod3===0);
check("Specified target104188 and improved residues",same(n.target_prefix,[10,4,18,8])&&n.states[0].mod11===0&&n.states[0].mod3===1);
check("Rejected candidate actual carry discrepancy",n.states[3].carries[n.states[3].width-4]===0&&o.states[3].carries[o.states[3].width-4]===1);
check("Original exact sixth correlated ports",o.states[1].paired[5]===8&&o.states[2].paired[5]===18&&o.states[3].paired[5]===16&&o.states[1].carries[8]===1&&o.states[2].carries[8]===0&&o.states[3].carries[8]===0);
check("Honest specified rejection in API",a.fixed_calculations.stronger104189_control_survives===false&&same(a.fixed_calculations.second_target_prefix,[10,4,18,8]));
const clean=(s+"\n"+c).replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
check("Ordinary kernel evaluation only",!/^\s*(?:axiom|constant|opaque|unsafe|elab)\b/m.test(clean)&&!/#eval\b/.test(clean)&&!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(clean));
check("Exact original resource options",same([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...input.parent.matchAll(/^set_option .+$/gm)].map(x=>x[0]))&&same([...c.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...input.parent.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
check("Balanced source/audit delimiters",[s,c,input.generic_audit,input.control_audit].every(balance));
check("No census/provider/native/ref action",a.new_census_queries===0&&a.compiler_invocations===0&&a.provider_acquisitions===0&&a.ref_changes===0&&input.fixed_data.search_performed===false);
return {schema:"p196-sixth-column-and-fixed-controls-author-checks-v1",status:"PASS",check_count:checks.length,checks,source_git_blobs:[gitBlob(s),gitBlob(c)],explicit_arguments:[23,0,0],output_fields:[2,45,25],complete_creation_inverse_files:8,stages:9,specified_seed_count:2,candidate_search:false,lean_execution:false,native_status:"PENDING"};
})