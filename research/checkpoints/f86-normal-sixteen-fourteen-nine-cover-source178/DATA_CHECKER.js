function decls(t){const ms=[...t.matchAll(/^(private )?(theorem|def|abbrev|lemma) ([A-Za-z0-9_]+)/gm)];return ms.map((m,i)=>{const end=i+1<ms.length?ms[i+1].index:t.length;const block=t.slice(m.index,end).split(/^#print axioms/m)[0].replace(/\nend [^\n]*\n?$/,"");const split=block.indexOf(":=");const head=block.slice(0,split);let dep=0,colon=-1;for(let j=0;j<head.length;j++){if("([{".includes(head[j]))dep++;if(")]}".includes(head[j]))dep--;if(head[j]===":"&&dep===0)colon=j;}return {name:m[3],private:!!m[1],block,header:head,type:head.slice(colon+1).trim(),telescope:head.slice(m[0].length,colon),proof:block.slice(split+2)};});}
function strip(s){s=s.trim();while(s[0]==="("){let d=0,end=-1;for(let i=0;i<s.length;i++){if(s[i]==="(")d++;if(s[i]===")")d--;if(d===0){end=i;break;}}if(end!==s.length-1)break;s=s.slice(1,-1).trim();}return s;}function splitTop(s,sep){let d=0,a=[],last=0;for(let i=0;i<s.length;i++){if("([{".includes(s[i]))d++;else if(")]}".includes(s[i]))d--;else if(d===0&&s.startsWith(sep,i)){a.push(s.slice(last,i).trim());last=i+sep.length;i+=sep.length-1;}}a.push(s.slice(last).trim());return a;}function args(t){let d=0,start=0,out=[];for(let i=0;i<t.length;i++){if(t[i]==="("){if(d===0)start=i+1;d++;}if(t[i]===")"){d--;if(d===0){const a=t.slice(start,i).match(/^\s*([^:]+):/);if(a)out.push(...a[1].trim().split(/\s+/));}}}return out;}
function verifyFourteenNineCover(files,H){
 const checks=[];const add=(name,pass)=>checks.push({name,pass:!!pass}),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const src=files["source/NormalSixteenFourteenNineCover.lean"],audit=files["source/NormalSixteenFourteenNineCoverAudit.lean"],parent=files["PARENT_SOURCE.lean.txt"],pa=files["PARENT_LITERAL_AUDIT.lean.txt"],supplier=files["PRIVATE_COPY_SUPPLIER.lean.txt"],scope=JSON.parse(files["SOURCE_SCOPE.json"]),api=JSON.parse(files["PUBLIC_INTERFACES.json"]),copy=JSON.parse(files["PRIVATE_COPY_PROVENANCE.json"]),app=JSON.parse(files["APPLICABILITY.json"]);
 const ds=decls(src),ls=decls(audit),ps=decls(parent),pl=decls(pa),ss=decls(supplier),pub=ds.filter(d=>!d.private),old=ps.find(d=>d.name.startsWith("same_u26")),oldl=pl.find(d=>d.name.startsWith("literal_same_u26"));
 add("whole source binding",eq(H.fingerprint(src),scope.source));add("whole audit binding",eq(H.fingerprint(audit),scope.audit));
 add("two current public endpoints",pub.length===2&&ls.length===2);
 add("exact 17/51 source and literal arguments",eq(pub.map(d=>args(d.telescope).length),[17,51])&&eq(ls.map(d=>args(d.telescope).length),[17,51]));
 add("five private declarations only",ds.filter(d=>d.private).length===5);
 for(const r of copy.copies){const d=ds.find(x=>x.name===r.name),s=ss.find(x=>x.name===r.name);add("exact whole copied helper "+r.name,d.block===s.block);add("copied helper fingerprint "+r.name,H.fingerprint(d.block).sha256===r.sha256);}
 for(let i=0;i<2;i++){
  add("full source interface "+i,api[i].source_header===pub[i].header&&api[i].source_type===pub[i].type);
  add("full literal interface "+i,api[i].literal_header===ls[i].header&&api[i].literal_type===ls[i].type);
  add("exact argument order "+i,eq(args(pub[i].telescope),args(ls[i].telescope))&&eq(api[i].arguments,args(pub[i].telescope)));
  add("literal direct application "+i,ls[i].proof.trim()==="P196.Research.NormalSixteenFourteenNineCover."+pub[i].name+" "+args(pub[i].telescope).join(" "));
 }
 const a=pub[1],l=ls[1],aparts=splitTop(strip(a.type),"∧"),lparts=splitTop(strip(l.type),"∧");
 add("original51 source telescope exact",a.telescope===old.telescope);
 add("original51 literal telescope exact",l.telescope===oldl.telescope);
 add("entire previous source conclusion exact",aparts.length===2&&strip(aparts[0])===strip(old.type));
 add("entire previous literal conclusion exact",lparts.length===2&&strip(lparts[0])===strip(oldl.type));
 const before=splitTop(strip(old.type),"∧")[1],lbefore=splitTop(strip(oldl.type),"∧")[1];
 const point="(Q U L j = 14 → U (j + 1) = 9 → Q U L (j + 1) = 9) ∧\n        ";
 const lpoint="((nextColumns (nextColumns (nextColumns U L) L) L) j = 14 → U (j + 1) = 9 → (nextColumns (nextColumns (nextColumns U L) L) L) (j + 1) = 9) ∧\n        ";
 add("exact source appendix inverse",aparts[1].split(point).length===2&&aparts[1].replace(point,"")===before);
 add("exact expanded appendix inverse",lparts[1].split(lpoint).length===2&&lparts[1].replace(lpoint,"")===lbefore);
 add("full previous proof result retained first",a.proof.includes("refine ⟨previous,?_⟩"));
 add("one same-parent selected witness",a.proof.split("previous.2 q30 u31 q32 u33 q34 q35 u37 u39").length===2);
 add("same j/base/run retained",a.proof.includes("⟨j,base,after,returned,next,noEleven,highBoundary,complementary,corridor,?_,run,later⟩"));
 add("same eight original guards",a.proof.includes("intro q30 u31 q32 u33 q34 q35 u37 u39"));
 add("new point remains conditional",a.proof.includes("intro fourteen nine"));
 add("room derived by exact width transport",a.proof.includes("rw [hLW]")&&a.proof.includes("Nat.lt_succ_self W")&&a.proof.includes("Nat.lt_trans insideW width"));
 add("no rich-context omega in actual proof",!a.proof.includes("omega"));
 add("generic has no Q premise",!pub[0].telescope.includes("Q "));
 add("generic uses only actual row equations",pub[0].proof.includes("row_high U L i hU room")&&pub[0].proof.includes("row_ng (R U L) L i hR room hcR"));
 add("new generic conclusion exactly Q_i9",pub[0].type==="Q U L i = 9");
 for(const s of ["uAfter","tNine","tAfter","rNine","rAfter"])add("explicit typed intermediate "+s,pub[0].proof.includes("have "+s+" :"));
 add("no new axiom or sorry",!/^\s*(axiom|opaque)/m.test(src)&&! /\b(sorry|admit)\b/.test(src+audit));
 add("single known parent import",eq(src.split("\n").filter(s=>s.startsWith("import ")),["import NormalSixteenFourteenCorridorEntry"]));
 add("old corridor not imported or reimplemented",!src.includes("theorem nine_step")&&!src.includes("first_non_nine_same_selected")&&!src.includes("import P196.Direct196Nongrowth.OneLowTwoBack"));
 add("finite exit remains unestablished",app.current_status==="LOCAL_NINE_COVER_DERIVED_SOURCE_ONLY_FINITE_EXIT_STILL_UNESTABLISHED");
 add("source-only status and no native",scope.status==="SOURCE_ONLY_UNCOMPILED"&&scope.no_native_call===true&&scope.new_object===null&&scope.canonical_pool_admission===false);
 const balanced=text=>{const stack=[];for(const c of text){if("([{".includes(c))stack.push(c);else if(")]}".includes(c)){const v=stack.pop();if("([{".indexOf(v)!==")]}".indexOf(c))return false;}}return stack.length===0;};
 add("balanced source punctuation",balanced(src));add("balanced literal punctuation",balanced(audit));
 return {schema:1,status:checks.every(x=>x.pass)?"PASS_SOURCE_ONLY_CURRENT_DATA":"FAIL",check_count:checks.length,failed_count:checks.filter(x=>!x.pass).length,checks,native_calls:0,parent_native_reruns:0,historical_author_suites_rerun:0};
}
