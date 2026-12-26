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


function stableJSON(v) {
  if(Array.isArray(v)) return "["+v.map(stableJSON).join(",")+"]";
  if(v&&typeof v==="object") return "{"+Object.keys(v).sort().map(k=>JSON.stringify(k)+":"+stableJSON(v[k])).join(",")+"}";
  return JSON.stringify(v);
}
function identical(a,b){return stableJSON(a)===stableJSON(b);}
function pyJSONGlobals(source){
  const matches=[...source.matchAll(/^([A-Z][A-Z0-9_]*) = /gm)], out={};
  for(let i=0;i<matches.length;i++){
    const m=matches[i],end=i+1<matches.length?matches[i+1].index:source.length;
    try{out[m[1]]=JSON.parse(source.slice(m.index+m[0].length,end).trim());}catch(_){}
  }
  return out;
}
function topDef(source,name){
  const start=source.indexOf("def "+name+"(");
  if(start<0)throw Error("Missing function "+name);
  const ends=[source.indexOf("\ndef ",start+1),source.indexOf('\nif __name__ == "__main__":',start+1)].filter(x=>x>=0);
  return source.slice(start,ends.length?Math.min(...ends):source.length).trimEnd();
}
function pythonDelimiterSanity(source){
  const stack=[];let i=0,strings=0;
  while(i<source.length){
    const ch=source[i];
    if(ch==="#"){const n=source.indexOf("\n",i);i=n<0?source.length:n+1;continue;}
    if(ch==='"'||ch==="'"){
      const triple=source.slice(i,i+3)===ch.repeat(3),quote=ch.repeat(triple?3:1);
      i+=quote.length;let closed=false;
      while(i<source.length){
        if(source[i]==="\\"){i+=2;continue;}
        if(source.slice(i,i+quote.length)===quote){i+=quote.length;closed=true;strings++;break;}
        i++;
      }
      if(!closed)throw Error("Unclosed Python string");
      continue;
    }
    if("([{".includes(ch))stack.push(ch);
    else if(")]}".includes(ch)){
      const expected={")":"(","]":"[","}":"{"}[ch];
      if(stack.pop()!==expected)throw Error("Mismatched Python delimiter at "+i);
    }
    i++;
  }
  if(stack.length)throw Error("Unclosed Python delimiter");
  if(/^\t/m.test(source))throw Error("Tab indentation");
  return {strings,balanced_delimiters:true,python_ast_executed:false};
}
function verifyJournal(j){
 const records=[];
 for(const f of j.files){
  if(gitBlob(f.before)!==f.baseline_git_blob||gitBlob(f.after)!==f.selected_git_blob)throw Error("Journal endpoints "+f.filename);
  let s=f.before;
  for(const stage of f.stages){
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Forward initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    if(s.slice(p.offset,p.offset+p.before.length)!==p.before)throw Error("Forward position "+stage.name);
    s=s.slice(0,p.offset)+p.after+s.slice(p.offset+p.before.length);
   }
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Forward terminal "+stage.name);
  }
  if(s!==f.after)throw Error("Whole forward "+f.filename);
  for(const stage of [...f.stages].reverse()){
   if(gitBlob(s)!==stage.after_git_blob)throw Error("Inverse initial "+stage.name);
   for(const p of [...stage.spans].reverse()){
    const at=p.offset+stage.spans.filter(q=>q.offset<p.offset).reduce((n,q)=>n+q.after.length-q.before.length,0);
    if(s.slice(at,at+p.after.length)!==p.after)throw Error("Inverse position "+stage.name);
    s=s.slice(0,at)+p.before+s.slice(at+p.after.length);
   }
   if(gitBlob(s)!==stage.before_git_blob)throw Error("Inverse terminal "+stage.name);
  }
  if(s!==f.before)throw Error("Whole inverse "+f.filename);
  records.push({file:f.filename,stages:f.stages.length,positions:f.stages.reduce((n,x)=>n+x.spans.length,0),forward_exact:true,inverse_exact:true});
 }
 return records;
}
function pyExports(wrapper,targets){
 const out=new Set(["__file__","__name__",...[...wrapper.matchAll(/^(?:def )?([A-Za-z_]\w*)\s*(?:=|\()/gm)].map(m=>m[1])]);
 for(const match of wrapper.matchAll(/for _name in \(([\s\S]*?)\):/g)){
  for(const m of match[1].matchAll(/"([A-Za-z_]\w*)"/g))out.add(m[1]);
 }
 for(const name of Object.keys(targets))out.add(name);
 return out;
}
function refs(source,prefix){return [...new Set([...source.matchAll(new RegExp("\\b"+prefix+"\\.([A-Za-z_]\\w*)","g"))].map(m=>m[1]))].sort();}

function verifyRawFour(x){
 const checks=[];function ck(name,pass,evidence={}){checks.push({id:checks.length+1,name,pass:!!pass,evidence});if(!pass)throw Error(name);}
 const s=x.source,a=x.api,e=a.endpoints[0],flat=t=>t.replace(/\s+/g,"");
 function decl(t,name){
  const m=new RegExp("^(?:private )?(?:theorem|def|abbrev) "+name+"\\b","m").exec(t);if(!m)throw Error(name);
  const rest=t.slice(m.index),next=/\n(?:private theorem|theorem|def|abbrev|#print|end)\b/.exec(rest);
  let out=rest.slice(0,next?next.index:rest.length).trimEnd();
  const doc=/\n\/--[^\n]*?-\s*\/\s*$/.exec(out);if(doc)out=out.slice(0,doc.index).trimEnd();return out;
 }
 ck("Exact selected16910-byte source",gitBlob(s)==="d227c29e8c35dca0dee762da684d0b71e40367e7"&&utf8(s).length===16910&&a.source_git_blob===gitBlob(s));
 ck("Exact complete initial source retained",gitBlob(x.initial)==="5c83739215c7cfebd0243d4653793dfe7636c28d");
 ck("Exact copied-helper donor identity",gitBlob(x.donor)==="592998463bf78db2cf24dadb191c16ffbb95f2d3");
 ck("Exact four direct dependencies plus Foundation",a.dependencies.length===5&&a.dependencies.every(d=>gitBlob(x.dependencies[d.module])===d.source));
 const imports=[...s.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
 ck("Direct import order excludes old592 helper source",identical(imports,a.dependencies.slice(0,4).map(d=>d.module))&&!imports.includes("P196.Actual196NongrowthAdjacency.ZeroGapTenFiveNineNineFourIncomingReturn"));
 ck("Full23 literal public type and one theorem",s.split(e.full_public_type+" := by").length===2&&s.match(/^theorem /gm)?.length===1);
 function params(h){const out=[];let d=0,start=-1;for(let i=h.indexOf("\n");i<h.length;i++){if(h[i]===":"&&d===0)break;if(h[i]==="("){if(!d)start=i;d++;}else if(h[i]===")"){d--;if(!d)out.push(...h.slice(start+1,i).split(":")[0].trim().split(/\s+/));}}return out;}
 const order=["v","c","b","a","V","C","B","A","hv","hc","hb","ha","hVC","hCB","hBA","hvc","hcb","hba","hW","h0","h1","h2","h3"];
 ck("All23 inputs and grouped width/join order",e.explicit_argument_count===23&&identical(e.argument_order,order)&&identical(params(e.full_public_type),order));
 ck("Four admissibilities and full finite SAME joins retained",["(hv : Admissible V v)","(hc : Admissible C c)","(hb : Admissible B b)","(ha : Admissible A a)","(hvc : ∀ i, i < C → nextColumns v V i = c i)","(hcb : ∀ i, i < B → nextColumns c C i = b i)","(hba : ∀ i, i < A → nextColumns b B i = a i)"].every(t=>e.full_public_type.includes(t)));
 ck("Only original successor-width and four outputs are inputs",e.full_public_type.includes("(hW : 4 ≤ nextWidth a A)")&&["10","4","18","9"].every((n,i)=>e.full_public_type.includes("(h"+i+" : nextColumns a A "+i+" = "+n+")")));
 const defNames=["OldestHead","OldestNineThird","OldestSplitFourth","NearestProfile","SecondProfile","ThirdProfile","FourIncomingReturn"];
 ck("All seven support definitions are complete and nonempty",typeof a.full_support_definitions==="string"&&a.full_support_definitions.trim().length>0&&s.includes(a.full_support_definitions)&&identical([...a.full_support_definitions.matchAll(/^def (\w+)/gm)].map(m=>m[1]),defNames));
 const profiles=Object.fromEntries(defNames.map(n=>[n,decl(s,n)]));
 ck("Nearest15 fields exact raw953e result",flat(profiles.NearestProfile.split(":=")[1])===flat(x.raw_profile_type.split(" :\n")[1].replaceAll("q","a").replaceAll("L","A")));
 ck("Second14 and Third14 fields retained",profiles.SecondProfile.split("∧").length===14&&profiles.ThirdProfile.split("∧").length===14);
 ck("Exact second21191 carry profile",["b 0 = 2 ∧ b 1 = 11 ∧ b 2 = 9 ∧ b 3 = 1","carry b 1 = 0 ∧ carry b 2 = 1 ∧ carry b 3 = 1 ∧ carry b 4 = 0","carry b (B-1) = 1 ∧ carry b (B-2) = 0","carry b (B-3) = 0 ∧ carry b (B-4) = 1"].every(t=>profiles.SecondProfile.includes(t)));
 ck("Exact third15910 carry profile",["c 0 = 1 ∧ c 1 = 5 ∧ c 2 = 9 ∧ c 3 = 10","carry c 1 = 0 ∧ carry c 2 = 0 ∧ carry c 3 = 0 ∧ carry c 4 = 1","carry c (C-1) = 0 ∧ carry c (C-2) = 1","carry c (C-3) = 1 ∧ carry c (C-4) = 1"].every(t=>profiles.ThirdProfile.includes(t)));
 const parts=profiles.FourIncomingReturn.split(":=")[1].split("∧").map(t=>t.trim());
 ck("All nine exact public result fields",identical(parts,["B = A","C = B","TwoElevenIncomingClockProfile v c V C","NearestProfile a A","SecondProfile b B","ThirdProfile c C","8 ≤ V","OldestNineThird v V","OldestSplitFourth v V 5 14"]));
 const helperNames=["late_column_facts","late_nongrowing_cell","growing_late_emissions","growing_nine_third","growing_fourteen_third_bounds_fourth","growing_interval_fourth"];
 const reuse=[...defNames.slice(0,3),...helperNames].map(n=>{const before=decl(x.donor,n),after=decl(s,n);return{name:n,before_git_blob:gitBlob(before),after_git_blob:gitBlob(after),exact:before===after,changes:after.split("\n").filter(l=>l.startsWith("  change ")),exact_without_changes:after.split("\n").filter(l=>!l.startsWith("  change ")).join("\n")===before};});
 ck("Three copied definitions exact",reuse.slice(0,3).every(t=>t.exact));
 ck("All six helper bodies exact except nine definitional index normalizations",reuse.slice(3).every(t=>t.exact_without_changes)&&reuse.reduce((n,t)=>n+t.changes.length,0)===9&&s.match(/^private theorem /gm)?.length===6,{reuse});
 ck("One full8 raw-profile application",s.split("ten_four_eighteen_nine_incoming_profile a A ha hW h0 h1 h2 h3").length===2);
 ck("bG exclusion uses actual target width to discharge the existing bound",s.includes("have hGrowWidth : B+1 = A")&&s.includes("growing_five_two_impossible b B hb (by omega) hG\n        hbOut0 hbOut1"));
 ck("Nearest full result and all4 b target outputs are SAME a",s.includes("⟨hA4, hA9, haNG, ha0, ha1, ha2, ha3,")&&[0,1,2,3].every(i=>s.includes("(hba "+i+" (by omega)).trans ha"+i)));
 ck("All six NG cells retain both low/reflected bounded recurrences",["late_nongrowing_cell b B 0","late_nongrowing_cell b B 1","late_nongrowing_cell b B 2","late_nongrowing_cell b B 3","late_nongrowing_cell c C 2","late_nongrowing_cell c C 3"].every(t=>s.includes(t)));
 ck("All six reflected cell bounds explicitly normalize their literal index",["change carry b (B-1) ≤ 1 at bh1","change carry b (B-2) ≤ 1 at bh2","change carry b (B-3) ≤ 1 at bh3","change carry b (B-4) ≤ 1 at bh4","change carry c (C-3) ≤ 1 at ch3","change carry c (C-4) ≤ 1 at ch4"].every(t=>s.includes(t)));
 ck("First b alternative not discarded before its supplied earlier joins",s.includes("have hb2Cases : b 2 = 4 ∨ b 2 = 9")&&s.includes("have hb3Two : b 3 = 2")&&s.includes("two_incoming_two_eleven_four_fourth_cases\n        v c V C hv hc hVC hvc (by omega)")&&s.includes("rw [hj3, hb3Two] at hFourth"));
 ck("Full11 common clock on exact SAME v,c",s.includes("two_incoming_two_eleven_clock v c V C hv hc hVC hvc\n    (by omega) ((hcb 0 (by omega)).trans hb0) ((hcb 1 (by omega)).trans hb1)"));
 ck("Width9 and oldest8 are derived conclusions",s.includes("have hBA' : B = A")&&s.includes("have hCB' : C = B")&&s.includes("have hC9 : 9 ≤ C := by omega")&&s.includes("have hV8 : 8 ≤ V := by omega"));
 ck("Both c third branches retained until fourth10 proof",s.includes("have hc2Cases : c 2 = 9 ∨ c 2 = 14")&&s.includes("have hc3 : c 3 = 10 := by")&&s.indexOf("have hc3 :")<s.indexOf("have hc2 :"));
 ck("Discarded14 branch uses the actual fourth10, not a three-column shortcut",s.includes("v V hv hV4 hvG hOldestHead ((hvc 2 (by omega)).trans hc2Fourteen)")&&s.includes("rw [hj3, hc3] at hFourthBound"));
 ck("Oldest third/fourth correlations apply only to the preserved SAME edge",s.includes("growing_nine_third v V hv hV4 hvG hOldestHead")&&s.includes("growing_interval_fourth v V 10 hv hV4 hvG hThird (by decide) (by decide)")&&s.includes("((hvc 3 (by omega)).trans hc3)"));
 ck("Final constructor retains all nine public result fields",s.includes("exact ⟨hBA', hCB', hClock, haProfile, hbProfile, hcProfile, hV8, hThird, hFourth⟩"));
 ck("Full imported23 type and all23 arguments exact",x.audit.includes(e.full_public_type.replace(/^theorem \w+/,"example")+" := by")&&x.audit.includes("exact "+e.short_name+" "+order.join(" "))&&x.audit.includes("#check @"+e.name));
 ck("Full types/support artifact matches source/API",x.types.types[e.name]===e.full_public_type&&x.types.support_definitions===a.full_support_definitions&&identical(x.types.explicit_argument_counts,[23]));
 ck("Exactly one full source axiom audit",identical([...s.matchAll(/^#print axioms (.+)$/gm)].map(m=>m[1]),[e.short_name]));
 ck("No unavailable syntax/private import/unsafe proof bypass",!/\b(?:sorry|admit|axiom|unsafe|native_decide|mkPrivateNameCore|mkConst|by_contra|elab)\b/.test(s.replace(/#print axioms/g,"")));
 ck("All source options match the donor",identical([...s.matchAll(/^set_option .+$/gm)].map(m=>m[0]),[...x.donor.matchAll(/^set_option .+$/gm)].map(m=>m[0])));
 const inv=verifyJournal(x.inverse);
 ck("All four full creation inverses",inv.length===4&&inv.every(t=>t.stages===1));
 const norm=x.inverse.initial_source_normalization;let cur=norm.before;
 for(const [before,after]of norm.edits){if(cur.split(before).length!==2)throw Error("Normalization location");cur=cur.replace(before,after);}
 ck("Exactly two initial bound normalizations, no other byte change",norm.edits.length===2&&norm.before===x.initial&&cur===s&&norm.after===s&&gitBlob(norm.before)===norm.before_git_blob&&gitBlob(norm.after)===norm.after_git_blob);
 for(const [before,after]of [...norm.edits].reverse()){if(cur.split(after).length!==2)throw Error("Inverse normalization");cur=cur.replace(after,before);}
 ck("Exact normalization inverse",cur===x.initial);
 ck("Scope remains necessary and native-pending",a.native_status==="PENDING"&&a.original196==="UNRESOLVED"&&a.scope.includes("No occurrence"));
 return{schema:"p196-ten-four-eighteen-nine-four-incoming-independent-mechanical-v1",status:"PASS",check_count:checks.length,checks,reused_declarations:reuse,complete_creation_inverses:inv,full23_argument_order:order,full_support_definitions:profiles,precaution:"Two added bh1/bh2 change statements are definitionally equal index normalization, not a measured native failure.",execution:{javascript_source_checks:true,new_scalar_queries:0,new_census:0,lean_execution:0,provider_acquisitions:0,ref_changes:0}};
}
return verifyRawFour(input);
})