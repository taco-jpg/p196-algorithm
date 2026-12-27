"use strict";
function verifyMask16ClockPeer(input) {
 const U=Function(input.utility.body+"\nreturn P196RawDataBytes;")();
 const id=s=>U.rawIdentity(U.utf8Encode(s,U.LIMITS.logical_record_bytes)),same=(a,b)=>JSON.stringify(a)===JSON.stringify(b),checks=[];
 function c(name,ok){checks.push({name,passed:!!ok});if(!ok)throw Error(name);}
 const r=input.records,s=r.selected_source.raw,old=r.source.raw,a=r.audit.raw,tr=JSON.parse(r.transform.raw),fix=JSON.parse(r.repair_inverse.raw);
 for(const [k,v] of Object.entries(r))c("exact whole "+k,same(id(v.raw),v.identity));
 c("utility identity",same(id(input.utility.body),input.utility.identity));
 c("seven unique full sources",input.sources.length===7&&new Set(input.sources.map(x=>x.module)).size===7);
 const map=new Map(input.sources.map(x=>[x.module,x])),order=new Map(input.sources.map((x,i)=>[x.module,i]));let edges=0;
 for(const x of input.sources){c("source "+x.module,same(id(x.body),{bytes:x.bytes,computed_git_blob:x.computed_git_blob,sha256:x.sha256}));for(const dep of x.imports.filter(t=>/^P196/.test(t))){edges++;c("import "+x.module+" -> "+dep,map.has(dep)&&order.get(dep)<order.get(x.module));}}
 c("eight import edges",edges===8);
 for(const pin of ["8cc6e7dfcddb5c8533a8f54c7543486291f64aed","0764ab529d7f04721c5b10f4c234f387e6c7ee31","5207a3b59edc247497c92b80195729de356335ed"])c("selected supplier "+pin,input.sources.some(x=>x.computed_git_blob===pin));
 const parent=map.get("P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenSeventeenImpossible").body;
 c("whole source donor",tr.whole_parent_source===parent);c("whole original source and audit",tr.source===old&&tr.audit===a);
 for(const k of Object.keys(tr.before)){c("parent declaration "+k,parent.includes(tr.before[k]));c("child declaration "+k,old.includes(tr.after[k]));}
 c("literal cell helper",tr.before.cell===tr.after.cell);
 c("private initial nongrowth caller",tr.after.first.includes("(hNG : carry q Q = 0)")&&!tr.after.first.includes("growing_ten_four_six_six_four_sixteen_seventh_le_sixteen"));
 c("growth exclusion removed exactly",tr.before.first.includes(tr.removed_first_growth_exclusion)&&!tr.after.first.includes(tr.removed_first_growth_exclusion));
 const head=tr.public_header,want=["w","v","u","q","t","W","V","U","Q","T","hw","hv","hu","hq","hWV","hVU","hUQ","hQT","hwv","hvu","huq","hqt","hT","hHead"];
 let args=[],p=head.indexOf("\n")+1;
 while(p<head.length){while(p<head.length&&/\s/.test(head[p]))p++;if(head[p]!=="(")break;let st=++p,d=1;while(d&&p<head.length){if(head[p]==="(")d++;if(head[p]===")")d--;p++;}args.push(...head.slice(st,p-1).split(":")[0].trim().split(/\s+/));}
 c("literal full24 caller",same(args,want));c("width8 and exact target",head.includes("(hT : 8 ≤ T)")&&head.includes("[10,4,6,6,4,16,8]"));c("only terminal growth conclusion",head.endsWith("carry q Q = 1"));
 c("header unchanged",old.includes(head+" := by")&&s.includes(head+" := by"));
 const mod="P196.Actual196NongrowthAdjacency.ZeroGapFourIncomingTenFourSixSixFourSixteenEightClock",name="four_incoming_mask16_first_growing";
 c("full imported example",a.includes(head.replace("theorem "+name,"example")+" := by"));
 c("all24 explicit applied arguments",a.includes("exact @"+mod+"."+name+" "+want.join(" ")));
 c("both public axiom prints",s.includes("#print axioms "+name)&&a.includes("#print axioms "+mod+"."+name));
 c("only one public theorem",[...s.matchAll(/^theorem\s+(\w+)/gm)].map(x=>x[1]).join()===name);
 const z=fix.stages[0];c("single complete proof repair",fix.stages.length===1&&fix.before===old&&fix.after===s);
 c("precise Std repair",z.before==="  by_contra hNot\n"&&z.after==="  apply Classical.byContradiction\n  intro hNot\n");
 c("repair forward",old.slice(0,z.position)+z.after+old.slice(z.position+z.before.length)===s);
 c("repair inverse",s.slice(0,z.position)+z.before+s.slice(z.position+z.after.length)===old);
 c("no residual unsupported tactic",!s.includes("by_contra"));
 for(const [label,span] of [
 ["growth complement bit","intro hNot\n  have hBit := carry_bounded q Q hq.2.2.1 Q (Nat.le_refl Q)\n  have hNG : carry q Q = 0 := by omega"],
 ["same q to t","mask16_first_nongrowing_profile q t Q T hq hQT hqt hT hNG hHead"],
 ["same u to q","mask16_second_incoming_profile u q U Q hu hUQ huq hQEight hQHead"],
 ["genuine M3 earlier edge","two_incoming_two_eleven_clock w v W V hw hv hWV hwv"],
 ["derived input room","have hWSeven : 7 ≤ W := by omega"],
 ["exact N3 reuse","five_leading_selected_triples_nongrowing u q U Q hu"],
 ["same final public10 bound","one_five_ten_ten_five_one_seventh_le_ten w W hw hWSeven"],
 ["same final16","have hSixteen : nextColumns w W 6 = 16 :=\n    (hwv 6 (by omega)).trans hv6"]
 ])c(label,s.includes(span));
 c("no holes or native shortcut",!/\b(sorry|admit|native_decide|axiom)\b/.test(s));
 const tables=[
 {u:[5,2,3,3,2,8,4],lo:[0,0,0,0,0,0,0,0],hi:[0,0,0,0,0,0,0,0],out:[10,4,6,6,4,16,8]},
 {u:[2,11,1,1,11,3,12],lo:[0,0,1,0,0,1,0,1],hi:[0,1,0,0,1,0,1,0],out:[5,2,3,3,2,8,4]},
 {u:[1,5,10,10,5,1,16],lo:[0,0,0,1,1,0,0,1],hi:[0,0,1,1,0,0,1,0],out:[2,11,1,1,11,3,12]}];
 for(const [n,t] of tables.entries())for(let i=0;i<7;i++)c("fixed physical cell "+n+"/"+i,Math.floor((t.u[i]+t.lo[i])/10)===t.lo[i+1]&&Math.floor((t.u[i]+t.hi[i+1])/10)===t.hi[i]&&(t.u[i]+t.lo[i])%10+(t.u[i]+t.hi[i+1])%10===t.out[i]);
 for(const [row,width,start] of [["q","Q",0],["u","U",3],["v","V",2]])for(let i=start;i<=6;i++)c("explicit low normalization "+row+"/"+i,s.includes("change carry "+row+" "+(i+1)+" = ("+row+" "+i+" + carry "+row+" "+i+") / 10 at hLow"+(i+1)));
 return {schema:"p196-mask16-independent-source-checks-v1",status:"PASS_SOURCE_ONLY",passed:checks.length,failed:0,checks,source:r.selected_source.identity,audit:r.audit.identity,full_arguments:24,project_nodes:7,project_edges:8,correction:r.repair_inverse.identity,native_execution:false,graph_enumeration:false,qualification:"Independent reading of Root companion and authorized Std repair. Reviewer authored reused mask48 source; no independent certification or compilation of that supplier is claimed."};
}
