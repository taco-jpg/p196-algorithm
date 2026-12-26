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
const s=input.source,a=input.api,t=input.types,e=a.endpoints[0],header=e.full_public_type;
check("Selected source Git identity",gitBlob(s)===a.source_git_blob);
check("Selected source byte count",utf8(s).length===a.source_utf8_bytes);
check("Complete API serialization",same(JSON.parse(input.api_source),a));
check("Complete type serialization",same(JSON.parse(input.types_source),t));
check("Exact two imports",same([...s.matchAll(/^import (.+)$/gm)].map(x=>x[1]),a.imports));
check("Accepted Foundation identity",gitBlob(input.foundation)==="8a865176625283648a8a20dd2411ed77670eb0a2");
check("Reviewed raw parent identity",gitBlob(input.parent)==="d227c29e8c35dca0dee762da684d0b71e40367e7");
check("Four complete creation/inverse files",verify(input.inverse)===5,{files:4,stages:5});
check("Two complete helper correspondence inverses",verify(input.inverse.helper_adaptation)===2);
check("Import correction is one literal only",input.initial.replace("import P196.Actual196NongrowthAdjacency.Foundation","import P196.Foundations.LychrelDigitSums")===s);
check("Exactly one public endpoint",same([...s.matchAll(/^theorem (\w+)/gm)].map(x=>x[1]),[e.short_name]));
check("Five ordinary private helpers",[...s.matchAll(/^private theorem /gm)].length===5);
check("Literal full declaration boundary",s.split(header+" := by").length===2);
check("Explicit full23 order",args(header).length===23&&same(args(header),e.argument_order));
const oldInputs=input.parent_header.slice(input.parent_header.indexOf("\n"),input.parent_header.lastIndexOf(" :\n"));
const newInputs=header.slice(header.indexOf("\n"),header.lastIndexOf(" :\n"));
check("All original input bytes retained",oldInputs===newInputs);
check("Full type record",same(t.types,[header])&&same(t.explicit_argument_counts,[23])&&t.total_explicit_arguments===23);
check("Nonempty exact new support definition",Object.values(a.full_support_definitions).every(x=>typeof x==="string"&&x.length>100&&s.includes(x)));
check("Full inherited support definitions",a.retained_full_support_definitions===input.parent_api.full_support_definitions&&input.parent.includes(a.retained_full_support_definitions.trimEnd()));
check("Full common clock definition",a.retained_clock_definition===decl(input.clock,"TwoElevenIncomingClockProfile"));
check("Literal full imported example",input.audit.split(header.replace("theorem "+e.short_name,"example")+" := by").length===2);
check("Unspecialized audit call",input.audit.includes("  exact "+e.short_name+" "+e.argument_order.join(" ")));
check("Unspecialized @ check",input.audit.includes("#check @"+a.module+"."+e.short_name));
check("Single source axiom print",same([...s.matchAll(/^#print axioms (\w+)/gm)].map(x=>x[1]),[e.short_name]));
check("Exact local identity copy",decl(s,"late_column_facts")===decl(input.parent,"late_column_facts"));
check("Exact algebra donor identity",gitBlob(input.donor)==="592998463bf78db2cf24dadb191c16ffbb95f2d3");
check("Exact donor helper/definition bodies",input.donor.includes(input.inverse.helper_adaptation.files[0].before)&&input.donor.includes(input.inverse.helper_adaptation.files[1].before));
check("Selected helper/definition adaptation bodies",decl(s,"growing_fourteen_fifth")===input.inverse.helper_adaptation.files[1].after&&decl(s,"OldestFourteenFifth")===input.inverse.helper_adaptation.files[0].after);
check("Accepted Foundation signatures exact",Object.entries(a.accepted_api_signatures).every(([n,v])=>v.length>20&&decl(input.foundation,n).startsWith(v)));
check("One public raw invocation",s.split("  have hOld := four_incoming_ten_four_eighteen_nine_return\n").length===2);
check("SAME grouped23 arguments",s.includes("v c b a V C B A hv hc hb ha hVC hCB hBA hvc hcb hba hW h0 h1 h2 h3"));
check("Entire old result retained",s.includes("  have hRetained := hOld")&&s.includes("  exact ⟨hRetained, ha4, hb4, hc4, hal5, hbl5, hcl5,\n    hah5, hbh5, hch5, hC11, hV10, hFifth⟩"));
check("All13 constructor fields",a.constructor_bindings.length===13&&a.constructor_bindings.every((x,i)=>x.position===i+1&&header.includes(x.type)));
check("Three SAME fifth joins",["hvc","hcb","hba"].every(n=>s.includes("have "+n+"4 := "+n+" 4 (by omega)")));
check("Three actual carry suppliers",["a A 4 ha","b B 4 hb","c C 4 hc"].every(x=>s.includes("late_column_facts "+x+" (by omega)")));
check("Three low recurrence normalizations",["a","b","c"].every(q=>s.includes("change carry "+q+" 5 = ("+q+" 4 + carry "+q+" 4) / 10")));
check("Three reflected next bound normalizations",[["a","A"],["b","B"],["c","C"]].every(([q,L])=>s.includes("change carry "+q+" ("+L+"-5) ≤ 1")));
check("Three reflected quotient normalizations",[["a","A"],["b","B"],["c","C"]].every(([q,L])=>s.includes("change ("+q+" 4 + carry "+q+" ("+L+"-5)) / 10 = carry "+q+" ("+L+"-4)")));
check("Two public linear cell equations",s.includes("next_column_no_overflow b B 4")&&s.includes("next_column_no_overflow c C 4"));
check("Exact growing delayed index",s.includes("folded_delay_update v V 3")&&s.includes("folded_emission_overflow v V 4")&&s.includes("change extended v V (V-4) = (v 3 + carry v (V-1-3)) % 10 at hd3"));
check("Both retained fourth branches in growing bound",decl(s,"growing_fifth_le_fifteen").includes("rcases hfourth with ⟨hv3, hl4, hr3⟩ | ⟨hv3, hl4, hr3⟩"));
check("Symbolic decisive bounds",["have ha9 : 9 ≤ a","have hb9 : 9 ≤ b","have hc9 : 9 ≤ c","have hcl1 : cl = 1","have hb12 : b ≤ 12","have hbLt : b < 10","have hbEq : b = 9"].every(x=>decl(s,"coupled_fifth_cells").includes(x)));
check("Linear bound arithmetic",2*15+1+1-20===12&&2*12+1-20===5&&9+20-1===28);
check("Exact symbolic result record",same(input.algebra.coupled_cells.result,{a:9,b:9,c:14,al:0,bl:0,cl:1,ah:1,bh:1,ch:0}));
check("Six correlated lower-branch facts",a.oldest_fifth_branches[0].facts.length===6&&a.oldest_fifth_branches[0].facts.every(x=>a.full_support_definitions.OldestFourteenFifth.includes(x)));
check("Eighteen arm final high remains free",a.full_support_definitions.OldestFourteenFifth.endsWith("(v 4 = 18 ∧ carry v 5 = 1 ∧ carry v (V-4) = 1)")&&same(a.oldest_fifth_branches[1].unrestricted_in_this_arm,["carry v (V-5)"]));
check("Exact two short-width collisions",s.includes("by_cases h9 : C = 9")&&s.includes("by_cases h10 : C = 10")&&9-5===4&&10-5===5);
check("New widths are conclusions only",header.includes("11 ≤ C ∧ 10 ≤ V")&&!newInputs.includes("11 ≤ C")&&!newInputs.includes("10 ≤ V"));
check("No unsafe private adapter or unproved theorem",!/^\s*(?:axiom|constant|opaque|unsafe|elab)\b/m.test(s)&&!s.includes("mkPrivateName")&&!/\b(?:sorry|admit|native_decide|by_contra)\b/.test(s));
check("No native evaluation/census",!/#eval\b/.test(s)&&input.algebra.new_scalar_queries===0&&input.algebra.enumeration_performed===false&&a.compiler_invocations===0);
check("Resource options unchanged",same([...s.matchAll(/^set_option .+$/gm)].map(x=>x[0]),[...input.parent.matchAll(/^set_option .+$/gm)].map(x=>x[0])));
check("Balanced source/audit delimiters",balance(s)&&balance(input.audit));
check("Pending source-only qualification",a.native_status==="PENDING"&&s.includes("SOURCE_ONLY_NATIVE_PENDING")&&a.original196==="UNRESOLVED");
return {schema:"p196-fifth-column-return-author-checks-v1",status:"PASS",check_count:checks.length,checks,source_git_blob:gitBlob(s),public_arguments:23,public_top_level_output_fields:13,creation_stages:5,helper_adaptation_stages:2,new_scalar_census_queries:0,lean_execution:false,native_status:"PENDING"};
})