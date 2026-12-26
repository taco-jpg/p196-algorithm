export function verifyThirdPlacementSource(input){
 const bytes=s=>Array.from(unescape(encodeURIComponent(s)),c=>c.charCodeAt(0));
 function sha1(s){const a=bytes(s),n=a.length*8; a.push(128);while(a.length%64!==56)a.push(0);for(const v of [Math.floor(n/4294967296),n>>>0])for(let i=3;i>=0;i--)a.push(v>>>(i*8)&255);let H=[0x67452301,0xefcdab89,0x98badcfe,0x10325476,0xc3d2e1f0];const R=(v,n)=>v<<n|v>>>(32-n);for(let p=0;p<a.length;p+=64){const w=[];for(let i=0;i<16;i++)w[i]=a[p+4*i]<<24|a[p+4*i+1]<<16|a[p+4*i+2]<<8|a[p+4*i+3];for(let i=16;i<80;i++)w[i]=R(w[i-3]^w[i-8]^w[i-14]^w[i-16],1);let [A,B,C,D,E]=H;for(let i=0;i<80;i++){const f=i<20?(B&C)|(~B&D):i<40?B^C^D:i<60?(B&C)|(B&D)|(C&D):B^C^D,k=i<20?0x5a827999:i<40?0x6ed9eba1:i<60?0x8f1bbcdc:0xca62c1d6,z=(R(A,5)+f+E+k+w[i])|0;E=D;D=C;C=R(B,30);B=A;A=z;}H=H.map((v,i)=>(v+[A,B,C,D,E][i])|0);}return H.map(x=>(x>>>0).toString(16).padStart(8,"0")).join("");}

 const git=s=>sha1("blob "+bytes(s).length+"\0"+s);

 const checks=[],add=(name,ok,details)=>{if(!ok)throw Error(name);checks.push({name,pass:true,details});},norm=s=>s.replace(/\s+/g," ").trim();
 const inspectClosure=function inspectClosure(input){
 const normalize=s=>s.replace(/\s+/g," ").trim();
 const binders=header=>{
   let s=header.replace(/^(?:theorem\s+\S+|example)\s*/,""),pos=0,names=[];
   while(pos<s.length){while(/\s/.test(s[pos]||"")&&pos<s.length)pos++;const open=s[pos];if(open===":")break;if(!"({[".includes(open||"\0"))throw Error("unexpected binder "+s.slice(pos,pos+30));const close={"(":")","{":"}","[":"]"}[open];let depth=1,j=pos+1;for(;j<s.length&&depth;j++){if(s[j]===open)depth++;else if(s[j]===close)depth--;}if(depth)throw Error("unclosed binder");const body=s.slice(pos+1,j-1);if(open==="("){const pre=body.slice(0,body.indexOf(":"));names.push(...pre.trim().split(/\s+/).filter(Boolean));}pos=j;}
   return names;
 };
 const rows=[];
 for(const r of input.records){
  const a=JSON.parse(input.texts[r.api]),list=a.public_endpoints||a.endpoints||[a], audit=input.texts[r.audit],source=input.texts[r.source];
  const examples=[...audit.matchAll(/^example\b/gm)].map(m=>{const end=audit.indexOf(":=",m.index);return audit.slice(m.index,end).trim();});
  const es=list.map((e,i)=>{
   const q=e.qualified||e.qualified_name||e.fully_qualified_name||e.endpoint||(a.module+"."+e.name),short=q.split(".").at(-1);
   const h=e.complete_public_type||e.full_public_type||e.full_type||e.full_source_header;
   const clean=h.replace(/\s*:=([\s\S]*)$/,"").trim();
   const at=source.indexOf("theorem "+short),end=source.indexOf(":=",at);
   const sourceHeader=source.slice(at,end).trim();
   const expectedCount=e.explicit_argument_count??(Array.isArray(e.explicit_arguments)?e.explicit_arguments.length:e.explicit_arguments);
   const args=binders(sourceHeader);
   return {endpoint:q,short,arguments:args,count:args.length,expectedCount,apiHeaderExact:sourceHeader===clean,apiHeaderNormalized:normalize(sourceHeader)===normalize(clean),auditHeaderExact:normalize(sourceHeader.replace(/^theorem\s+\S+/,"example"))===normalize(examples[i]||""),auditCallsEndpoint:new RegExp("\\b"+short+"\\b").test(audit),full_type:sourceHeader};
  });
  rows.push({module:r.module,source:r.source,api:r.api,audit:r.audit,endpoints:es,example_count:examples.length,print_names:[...source.matchAll(/^#print axioms\s+(.+)$/gm)].map(x=>x[1])});
 }
 return rows;
};
 const idx=input.index,inv=input.inverse,creation=[];
 for(const h of inv.stages){const selected=input.texts[h.role]??h.after;add("complete creation/inverse "+h.role,h.position===0&&h.before===""&&git(h.before)===h.before_blob&&git(h.after)===h.after_blob&&h.after===selected&&h.after_blob===idx.files[h.role].git_blob,{role:h.role,before:h.before_blob,after:h.after_blob,bytes:bytes(h.after).length});creation.push({role:h.role,git_blob:h.after_blob});}
 const generic=input.texts.source,actual=input.texts.actual_source,apis=[input.genericApi,input.actualApi],sources=[generic,actual],auditStrings=[input.texts.generic_audit,input.texts.actual_audit];
 const records=apis.map((a,i)=>({module:a.module,source:idx.files[i?"actual_source":"source"].git_blob,api:idx.files[i?"actual_api":"generic_api"].git_blob,audit:idx.files[i?"actual_audit":"generic_audit"].git_blob}));
 const textMap={};for(const role of ["source","actual_source","generic_api","actual_api","generic_audit","actual_audit"])textMap[idx.files[role].git_blob]=input.texts[role];
 const inspected=inspectClosure({records,texts:textMap});
 add("full32 generic and full12 actual argument counts",inspected[0].endpoints[0].count===32&&inspected[1].endpoints[0].count===12,{counts:inspected.map(r=>r.endpoints[0].count)});
 add("both complete API types byte-exact to source",inspected.every(r=>r.endpoints.every(e=>e.apiHeaderExact&&e.count===e.expectedCount)),{});
 add("both imported examples preserve the whole unspecialized type",inspected.every(r=>r.example_count===1&&r.endpoints[0].auditHeaderExact),{});
 add("full audit application order is exact",apis.every((a,i)=>{const e=a.endpoints[0];return norm(auditStrings[i]).includes("exact "+e.name+" "+e.argument_order.join(" "));}),{});
 add("each source and audit has exactly its one axiom print",apis.every((a,i)=>[sources[i],auditStrings[i]].every(s=>{const v=[...s.matchAll(/^#print axioms\s+(\S+)/gm)].map(x=>x[1].split(".").at(-1));return v.length===1&&v[0]===a.endpoints[0].name;})),{});
 const imports=s=>[...s.matchAll(/^import\s+(.+)$/gm)].map(x=>x[1]);
 add("generic imports Foundation alone",JSON.stringify(imports(generic))==='["P196.Foundations.LychrelDigitSums"]',{});
 add("actual imports exactly frozen parent plus new generic",JSON.stringify(imports(actual))===JSON.stringify([input.parentModule,input.genericApi.module]),{});
 function decl(s,n){const m=new RegExp("^(?:private )?(?:theorem|def|structure) "+n+"\\b","m").exec(s);if(!m)throw Error(n);const tail=s.slice(m.index),next=/\n(?:private )?(?:theorem|def|structure)\s+\w+/.exec(tail);return tail.slice(0,next?next.index:tail.length).trim();}
 add("both ordinary physical-cell helper bodies exactly reused",["ng_cell","g_cell"].every(n=>decl(generic,n)===decl(input.helperSource,n)),{source:"53bdc5c26fb6e6d8322705b5bc275ea931ea3687"});
 const ph=inv.parent_header;let h=ph.before;
 for(const s of ph.stages){if(h.slice(s.position,s.position+s.before.length)!==s.before)throw Error("parent forward position");h=h.slice(0,s.position)+s.after+h.slice(s.position+s.before.length);}
 add("complete parent header rename-plus-append forward",h===ph.after&&input.parentSource.includes(ph.before)&&actual.includes(ph.after),{});
 for(const s of [...ph.stages].reverse()){if(h.slice(s.position,s.position+s.after.length)!==s.after)throw Error("parent inverse position");h=h.slice(0,s.position)+s.before+h.slice(s.position+s.after.length);}
 add("complete parent header inverse",h===ph.before,{});
 const names=s=>s.split(",").map(x=>x.trim()).filter(Boolean);
 const obtain=/obtain ⟨(hk77[\s\S]*?)⟩ :=\n\s*actual196_residual_outer_five_two_growth_places/.exec(actual);
 const refine=/refine ⟨(hk77[\s\S]*?), \?_⟩/.exec(actual);
 const retained=names(obtain[1]),returned=names(refine[1]);
 add("all85 parent witness/fact bindings retained in exact order",retained.length===85&&JSON.stringify(retained)===JSON.stringify(returned)&&JSON.stringify(retained)===JSON.stringify(inv.retained_actual_bindings),{bindings:retained});
 add("original twelve caller arguments and sole parent call",actual.split("actual196_residual_outer_five_two_growth_places").length-1===1&&actual.includes("k d p L j hcan hrep hj hgeom hhead hNines hTail"),{});
 const guard="carry b B = 0 → p 1 = 9 → carry s S = 0 → p 3 = 9 →";
 add("new result keeps explicit bNG/p1nine/sNG/p3nine guards",ph.stages[1].after.includes(guard)&&actual.includes("intro hbNG hpNine hsNG hpThird"),{guard});
 add("third placement is internally selected from retained alternatives",actual.includes("rcases hPlaces hbNG hpNine with hFirst | hThird")&&actual.includes("have hsG : carry s S = 1 := hFirst.1"),{});
 add("b241714 profile is selected with actual third-nine guard",actual.includes("rcases hSupport with")&&actual.includes("⟨hpFour, _⟩ | ⟨_, hProfile⟩")&&actual.includes("hProfile.2.1, hProfile.2.2.1, hProfile.2.2.2.1")&&input.secondSupport.includes("b 3 = 9 ∧ PrefixCarryProfile a L 2 4 17 14"),{support_source:"f9e170b0bcc16581c003ccb2c2dc11eb4a3c6729"});
 const transports=["hTU","hSU","hRU","hQU","hAU","hBU"];
 add("same seven rows and retained U>=4 supplied to full generic",actual.includes("u t s r q a b U hU4 hu")&&transports.every(x=>actual.includes(x)),{});
 add("all six original finite joins are transported explicitly",["(by simpa only [hTU] using hut)","(by simpa only [hTU, hSU] using hts)","(by simpa only [hSU, hRU] using hsr)","(by simpa only [hRU, hQU] using hrq)","(by simpa only [hQU, hAU] using hqa)","(by simpa only [hAU, hBU] using hab)"].every(x=>actual.includes(x)),{});
 const type=input.genericApi.endpoints[0].full_type,result=type.slice(type.indexOf("(hbThree : b 3 = 14) :")+"_x".length+"(hbThree : b 3 = 14)".length).trim();
 function splitTop(s){let depth=0,out=[],start=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))depth++;else if(")]}".includes(s[i]))depth--;else if(s[i]==="∧"&&depth===0){out.push(s.slice(start,i).trim());start=i+1;}}out.push(s.slice(start).trim());return out;}
 const genericFields=splitTop(result);
 add("generic conclusion has exactly28 necessary fields",genericFields.length===28,{fields:genericFields});
 let moved=result;for(const [row,width] of [["a","A"],["q","Q"],["r","R"],["s","S"],["t","T"]])moved=moved.replace("carry "+row+" (("+ (row==="a"?"U+2":"U+1") +")-4)","carry "+row+" ("+width+"-4)");
 const added=ph.stages[1].after,at=added.indexOf("a 1 = 2"),tail=added.slice(at).trim().slice(0,-1).trim();
 add("all28 fields transported exactly to original widths",norm(moved)===norm(tail),{});
 add("all five actual low/reflected cut4 pairs retained",["carry a 4 = 1 ∧ carry a (A-4) = 0","carry q 4 = 0 ∧ carry q (Q-4) = 1","carry r 4 = 0 ∧ carry r (R-4) = 1","carry s 4 = 1 ∧ carry s (S-4) = 0","carry t 4 = 0 ∧ carry t (T-4) = 1"].every(s=>norm(ph.after).includes(s)),{});
 add("index3 is interior at the U=4 boundary",generic.includes("(hU : 4 ≤ U)")&&generic.includes("g_cell u U 3 hu huG (by decide) (by omega)")&&!type.includes("U-4 > 0"),{});
 const stripped=s=>s.replace(/\/-[\s\S]*?-\//g,"").replace(/--[^\n]*/g,"");
 add("ordinary proof source has no holes/meta/native-decide constructs",[generic,actual].every(s=>!(/\b(sorry|admit|axiom|native_decide|elab|unsafe)\b/).test(stripped(s))),{});
 const data=input.scalarData,clock={u:1,t:0,s:0,r:0,q:1,a:0},order=["u","t","s","r","q","a"],next={u:"t",t:"s",s:"r",r:"q",q:"a",a:"b"};let equations=0,emissions=0;
 for(const rec of data.u){for(const row of order){const z=rec[row];if(z.row[0]!==data.sourceHeads[row]||z.low[0]!==0||z.high[0]!==clock[row])throw Error("saved local head");for(let i=0;i<4;i++){const x=z.row[i],l=z.low[i],r=z.high[i],ln=z.low[i+1],rn=z.high[i+1];if(x<0||x>18||[l,r,ln,rn].some(v=>v!==0&&v!==1))throw Error("saved bit/range");if(ln!==Math.floor((x+l)/10)||r!==Math.floor((x+rn)/10))throw Error("saved carry");equations+=2;const y=clock[row]?(i===0?(x+l)%10+1:(x+l)%10+(z.row[i-1]+r)%10):(x+l)%10+(x+rn)%10,child=next[row]==="b"?data.bPrefix:rec[next[row]].row;if(y!==child[i])throw Error("saved emission");emissions++;}}}
 add("eight already-saved local configurations satisfy384 carry equations and192 emissions",data.u.length===8&&equations===384&&emissions===192,{new_candidates_generated:0,old_census_rerun:false});
 const profiles={a:[1,2,8,17],q:[10,10,7,9],r:[5,5,3,9],s:[2,12,11,9],t:[1,6,5,9]},ports={a:[1,0],q:[0,1],r:[0,1],s:[1,0],t:[0,1]};
 add("all28 claims hold on saved configurations without a converse claim",data.u.every(rec=>Object.entries(profiles).every(([r,v])=>JSON.stringify(rec[r].row)===JSON.stringify(v)&&rec[r].low[4]===ports[r][0]&&rec[r].high[4]===ports[r][1])&&[5,14].includes(rec.u.row[1])&&[0,9].includes(rec.u.row[2])&&[9,18].includes(rec.u.row[3])),{saved_local_configurations:8});
 return {schema:"p196-third-placement-independent-mechanical-v1",status:"PASS_SOURCE_API_REVIEW_NATIVE_PENDING",check_count:checks.length,checks,complete_creations:creation,full_endpoints:inspected,retained_parent_bindings:retained,new_profile_fields:genericFields,actions:{native:0,old_proof_reexecution:0,new_census:0,provider_logs:0,payloads:0,refs:0}};
}
