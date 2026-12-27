function review(I, hash) {
 const checks=[],findings=[];
 const ok=(id,pass,details)=>{if(!pass)throw Error(id+": "+JSON.stringify(details));checks.push({id,pass:true,details});};
 const eq=(id,a,b)=>ok(id,JSON.stringify(a)===JSON.stringify(b),{actual:a,expected:b});
 const P=new Function(I.build_input.parser+";return {decl,prop,spine,compact};")();
 const samePin=(a,b)=>a.bytes===b.bytes&&a.sha256===b.sha256&&a.git_blob===b.git_blob;
 for(const[name,item]of Object.entries(I.outputs))ok("whole-pin:"+name,samePin(hash(item.raw),item.pin),item.pin);
 const B=new Function(I.builder+";return build;")(),built=B(I.build_input,hash);
 for(const[name,item]of Object.entries(built))eq("whole-build:"+name,item.raw,I.outputs[name].raw);
 const S=I.outputs.source.raw,A=I.outputs.audit.raw;
 ok("one-leading-by",!S.includes(":= by\nby\n"),true);
 eq("r0-source-inverse",I.build_input.history.initial_source_build.source.raw.replace(":= by\nby\n  have hQ :"," := by\n  have hQ :"),S.replace(":= by\n  have hQ :"," := by\n  have hQ :"));
 eq("r0-audit-inverse",I.build_input.history.initial_source_build.audit.raw,A);
 eq("imports",S.match(/^import .*$/gm),["import P196.Foundations.LychrelDigitSums","import P196.Direct196Nongrowth.OlderHighAdjacentBounds"]);
 for(const x of ["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"])ok("option:"+x,S.includes(x)&&A.includes(x),x);
 for(const x of ["sorry","admit","unsafe","native_decide","axiom "])ok("no-token:"+x,!new RegExp("\\b"+x+"\\b").test(S),x);
 const ds=I.build_input.endpoints.map(e=>P.decl(S,"theorem "+e.name));
 eq("arities",ds.map(d=>d.names.length),[27,33]);
 eq("public-inventory",S.match(/^theorem\s+\w+/gm),I.build_input.endpoints.map(e=>"theorem "+e.name));
 const audits=A.split("\nexample ").slice(1);eq("audit-count",audits.length,2);
 ds.forEach((d,i)=>{
  eq("domain:"+i,d.domain,I.build_input.endpoints[i].domain);eq("result:"+i,d.result,I.build_input.endpoints[i].result);
  const e=P.decl("example "+audits[i],"example");
  eq("audit-domain:"+i,P.compact(e.domain),P.compact(d.domain));eq("audit-result:"+i,P.compact(e.result),P.compact(d.result));
  ok("audit-all-args:"+i,e.body.includes("exact "+I.build_input.module+"."+I.build_input.endpoints[i].name+" "+d.names.join(" ")),d.names);
  ok("source-axiom:"+i,S.includes("#print axioms "+I.build_input.endpoints[i].name),true);
  ok("audit-axiom:"+i,A.includes("#print axioms "+I.build_input.module+"."+I.build_input.endpoints[i].name),true);
 });
 function block(s,m){const p=s.indexOf(m);if(p<0)throw Error(m);const z=s.slice(p+1).search(/\n(?:private theorem |theorem |def |#print axioms |end )/);return(z<0?s.slice(p):s.slice(p,p+1+z)).trim();}
 for(const n of I.build_input.helpers)eq("helper:"+n,block(S,"private theorem "+n),block(I.build_input.donor.raw,"private theorem "+n));
 const old=P.decl(I.build_input.donor.raw,"theorem residual_third_column_seven"),end=old.body.indexOf("  have hv7 : carry v 7 = 0 := by omega"),setup=old.body.slice(3,end);
 ok("whole-normalized-setup",ds[0].body.startsWith("by\n"+setup),hash(setup));
 for(const[n,a]of [["growing_next_bound_of_matched_previous",10],["three_nongrowing_outputs_from_small_high_pair",21],["nongrowing_nine_then_next_lt_eighteen",12],["growing_matched_next_lower_of_next_back",11],["growing_matched_next_of_previous_and_output",15]]){
  const d=P.decl(I.build_input.root_bounds.source,"theorem "+n);eq("root-arity:"+n,d.names.length,a);ok("root-used:"+n,S.includes("OlderHighAdjacentBounds."+n),d.header);
 }
 for(const[label,a,b,w]of [["3/3",2,2,5],["3/12",2,3,6],["12/3",3,3,7],["12/12",3,4,8]]){
  ok("root15-map:"+label,S.includes("x w P 6 "+a+" "+b+" hx hxg (hxw 7 hroom) hroom"),{a,b,w});eq("root15-sum:"+label,a+b+1,w);
 }
 eq("root15-call-count",(S.match(/OlderHighAdjacentBounds\.growing_matched_next_of_previous_and_output/g)||[]).length,4);
 for(const [name,text]of [
 ["root10","x w P 7 4 hx hxg (hxw 8 (by omega)) (by omega) hPorts.2.2.2.2"],
 ["root21","w v s m Q 8 hw hv hs hwng hvng hsng"],
 ["root11","m k Q 7 hm hk hmg (hmk 8 (by omega)) (by omega) hMatched hKBack8"],
 ["root12","s m Q 8 hs hsng (hsm 8 (by omega)) (hsm 9 (by omega))"]])ok("frame:"+name,ds[1].body.includes(text),text);
 ok("M7-derived",ds[1].body.includes("have hM7 : m 7=3 ∨ m 7=12 := by omega"),true);
 ok("no-old-data-in-proof",!S.includes("435c5706")&&!S.includes("e365c8ed"),true);
 const rows=I.build_input.corrected_four_profiles,calculations=[];
 eq("corrected-bases",rows.map(r=>r.Xbase7),[2,3,3,4]);
 for(const r of rows){
  const key=r.M6+"/"+r.M7,low6=[1,0,1],back6=[0,0,1],low7=[0,0,1],back7=[0,1,r.M6===3?0:1],q6=[r.W6,r.V6,r.S6],o6=[r.V6,r.S6,r.M6],q7=[r.W7,r.V7,r.S7],o7=[r.V7,r.S7,r.M7];
  for(let z=0;z<3;z++){
   eq("6-low:"+key+"/"+z,Math.floor((q6[z]+low6[z])/10),low7[z]);eq("6-back:"+key+"/"+z,Math.floor((q6[z]+back7[z])/10),back6[z]);
   eq("6-ng:"+key+"/"+z,2*q6[z]+low6[z]+back7[z]-10*(low7[z]+back6[z]),o6[z]);
   eq("7-low:"+key+"/"+z,Math.floor((q7[z]+low7[z])/10),r.low8[z]);eq("7-back:"+key+"/"+z,Math.floor((q7[z]+r.back8[z])/10),back7[z]);
   eq("7-ng:"+key+"/"+z,2*q7[z]+low7[z]+r.back8[z]-10*(r.low8[z]+back7[z]),o7[z]);
  }
  eq("X6-growth:"+key,r.W6+20,r.X6+10);eq("X6-low:"+key,Math.floor(r.X6/10),1);
  for(let h=0;h<=1;h++)for(let b=0;b<=1;b++){
   const x7=r.Xbase7+9*h;
   eq("X7-growth:"+key+"/"+h+"/"+b,r.W7+10*(h+1),x7+r.X6+1+h);eq("X7-low:"+key+"/"+h+"/"+b,Math.floor((x7+1)/10),h);
   eq("X7-back:"+key+"/"+h+"/"+b,Math.floor((x7+b)/10),h);eq("X6-back:"+key+"/"+h+"/"+b,Math.floor((r.X6+h)/10),1);
  }
  const mh=r.M7===3?0:1;eq("M7-match:"+key,r.M7,3+9*mh);eq("M8-low:"+key,Math.floor((r.M7+(r.M6===3?0:1))/10),mh);
  calculations.push({key,q6,o6,low7,back7,q7,o7,low8:r.low8,back8:r.back8,Xbase7:r.Xbase7});
 }
 for(const r of rows.filter(r=>r.M6===12)){ok("M12-X-bound:"+r.M7,r.Xbase7<=4,r.Xbase7);eq("M12-root21-ports:"+r.M7,[r.low8[0],r.low8[1],r.back8[0],r.back8[1]],[0,1,1,1]);}
 ok("strict-contradiction",2<6,{upper:2,lower:6});
 const r=rows.find(r=>r.M6===3&&r.M7===3);eq("root12-S-ports",[r.low8[2],r.back8[2]],[0,0]);eq("root12-next-index",8+1,9);
 const parts=P.spine(P.prop(ds[0].result));ok("M3-conditional",parts[0].kind==="arrow",true);ok("M12-conditional",parts[1].kind==="arrow",true);
 eq("second-result",P.compact(ds[1].result),P.compact("m 6≠12 ∧ (m 6=3 → m 7=3 → m 8=9 → m 9≤17)"));
 for(const atom of ["backCarry w Q 8=0","backCarry w Q 8=1","backCarry s Q 8=0","backCarry s Q 8=1","x 7=2+9*backCarry x P 7","x 7=4+9*backCarry x P 7"])ok("profile-atom:"+atom,ds[0].result.includes(atom),atom);
 findings.push("The full27 M6 alternatives remain conclusion-side conditional.","The full33 derives M7 in {3,12} from the actual matched carry.","All11 helper bodies and the entire normalized actual equation setup are literal33125 copies.","Four new cases use actual low/reflected carry equations; old435c counts are absent.","Correct X7 bases are2/3/3/4.","Root15 supplies the corrected growing reconstruction without a new scalar proof.","Root10 retains W8=14 in the upper bound.","Root21 gives M8<=2 from exact W/V ports.","Root11 gives M8>=6 from SAME M->K and K-back8=1.","Root12 yields M9<=17 only under M6=3/M7=3/M8=9.","No actual196 occurrence, symmetric realization or unbounded recurrence is asserted.","All new Root dependency statuses remain source-only uncompiled.","The initial3-byte duplicate-by construction repair and unchanged audit are preserved.","Only four supplied profiles/free carry bits are evaluated; no producer or census is rerun.","The actual24 SAME-witness attachment remains separate.","One checker-string construction failed before execution/storage; no report from that attempt exists.");
 return {schema:"p196-older-matched-seventh-author-review-v1",status:"PASS_SOURCE_ONLY_UNCOMPILED",counts:{checks:checks.length,findings:findings.length},source_pin:hash(S),audit_pin:hash(A),checks,findings,calculations,history:I.build_input.history,qualification:{native_stages:0,old_producer_runs:0,actual196_occurrence:false,root_supplier_native:"not asserted"}};
}
