function review(input,H) {
 const {source:s,audit:a,api,dependencies:dep}=input.candidate;
 const checks=[];const check=(name,pass,detail)=>checks.push({name,pass:!!pass,detail});
 const equal=(x,y)=>JSON.stringify(x)===JSON.stringify(y);
 const pin=(a,b)=>a.bytes===b.bytes&&a.git_blob===b.git_blob&&a.sha256===b.sha256;
 check("entire-source-pin",pin(H(s),api.source_pin),H(s));
 check("entire-audit-pin",pin(H(a),api.audit_pin),H(a));
 const ep=api.endpoints[0],mark="theorem "+ep.short_name,start=s.indexOf(mark),stop=s.indexOf(" := by",start);
 check("complete226-byte-public-type",s.slice(start+mark.length,stop)===ep.raw_type&&H(ep.raw_type).bytes===226&&pin(H(ep.raw_type),ep.raw_type_pin));
 check("original-actual-inputs",ep.raw_type.includes("(hW : 5≤W) (ab : a<2)")&&ep.raw_type.includes("Canonical (orbit 196 k) digits W")&&ep.raw_type.includes("[11,8+9*a,15,9]"));
 check("ordered-eight-input-audit",equal(ep.caller_order,["k","W","a","digits","hW","ab","can","word"])&&a.includes(ep.name+" "+ep.caller_order.join(" ")));
 check("one-public-endpoint",api.endpoints.length===1&&(s.match(/^theorem /gm)||[]).length===1);
 for(const pred of api.predicates){
  check("entire-definition:"+pred.short_name,s.includes(pred.declaration)&&pin(H(pred.declaration),pred.pin),pred.pin);
  check("expanded-audit:"+pred.short_name,a.includes(pred.body+" := by\n  rfl")&&a.includes("#print "+pred.name));
 }
 check("two-complete-predicates",api.predicates.length===2&&equal(api.predicates.map(x=>x.pin.bytes),[569,466]));
 const step=api.predicates[0],history=api.predicates[1];
 check("full-canonical-step",step.body.includes("Canonical (orbit 196 (k-1)) earlier W")&&step.body.includes("Admissible W (columnSum earlier W)")&&step.body.includes("nextWidth (columnSum earlier W) W=W"));
 check("full-map-and-physical-ports",step.body.includes("∀ i, i<W → nextColumns (columnSum earlier W) W i=columnSum digits W i")&&step.body.includes("wordPrefix (DecimalDigits.carry (columnSum earlier W)) 5=lower")&&step.body.includes("wordPrefix (fun i => DecimalDigits.carry (columnSum earlier W) (W-i)) 5=upper"));
 check("first-SAME-row",history.body.includes("SameNongrowingStep k W digits e [5,14,7,4] [0,0,1,0,0] [0,1,0,0,1]"));
 check("second-SAME-row",history.body.includes("SameNongrowingStep (k-1) W e f [2,17,3,2] [0,0,1,0,0] [0,1,0,0,0]"));
 check("third-SAME-row",history.body.includes("SameNongrowingStep (k-2) W f g [1,8,11,10] [0,0,0,1,1] [0,0,1,1,1]"));
 check("clock-conversion-keeps-f",s.includes("simpa only [Nat.sub_sub,Nat.reduceAdd] using fStep.1")&&s.includes("two_seventeen_three_step (k-2) W f hW fCan fWord"));
 check("three-width-equalities-after-mode",(s.match(/have sameK : K=W := by simpa only \[nextWidth,zero,if_true\] using width/g)||[]).length===3);
 check("accepted-clock-and-a1-obstruction",s.includes("Actual196FourteenSourceNineReturnSlice.actual_width_five_three k W digits hW can")&&s.includes("actual_nongrowing_image_eleven_seventeen_impossible\n          (k-1) W e (by omega) (by omega) eCan zero"));
 check("new-scalar-keeps-physical-reverse-cut",s.includes("have back1 := selectedUpper[high_transition] q K 1 ad")&&s.includes("high1Bit high2Bit low2 back1 emission1 emission2"));
 check("generic-inverses-and-growing-bound-reused",s.includes("nongrowing_inverse_unique\n      v x lo hi b")&&s.includes("nine_zero_ports\n      x b")&&s.includes("growing_output_bounds\n          2 1 17"));
 check("no-proof-escape",!/\b(sorry|admit|native_decide|unsafe|axiom|implemented_by|extern)\b/.test(s+"\n"+a));
 const bodies=Object.values(dep.full_supplier_sources);
 for(const body of bodies)check("whole-accepted-source:"+body.module,pin(H(body.body),body.source_pin||body.pin));
 for(const face of dep.complete_imported_interfaces){const body=bodies.find(x=>x.module===face.defining_module);check("full-supplier-header:"+face.name,!!body&&body.body.includes(face.declaration));}
 check("all-seventeen-headers",dep.complete_imported_interfaces.length===17);
 const privateUses=[...new Set([...s.matchAll(/selectedUpper\[([A-Za-z_][A-Za-z_0-9]*)\]/g)].map(m=>m[1]))].sort();
 check("private-references-bound-to-accepted-module",privateUses.every(x=>dep.private_name_bindings.declarations.includes(x))&&dep.private_name_bindings.defining_module==="P196.Actual196NongrowthAdjacency.FiveNineUpperSmallIncomingProfile",privateUses);
 check("macro-constructs-only-name",s.includes("(Lean.mkPrivateNameCore supplier (supplier ++ n.getId))")&&!s.includes("Lean.mkSorry"));
 const norm=r=>[r.source.bytes,r.source.git_blob,r.source.sha256,r.object.bytes,r.object.git_blob,r.object.sha256,r.imports];
 const known=new Map(input.known_accepted.map(r=>[r.module,norm(r)]));
 const matched=[],unmatched=[],conflicts=[];
 for(const r of dep.accepted_provider_closure){if(!known.has(r.module))unmatched.push(r);else if(equal(known.get(r.module),norm(r)))matched.push(r.module);else conflicts.push(r.module);}
 check("all106-known-accepted-pairs",matched.length===106&&conflicts.length===0,{matched:matched.length,conflicts});
 check("only-addition-original-UpperSmall",unmatched.length===1&&unmatched[0].module===dep.private_name_bindings.defining_module);
 const upper=unmatched[0],accepted=input.original_upper_receipt.accepted.find(x=>x.module===upper.module);
 check("original-standalone-acceptance",accepted?.status==="STANDALONE_ACCEPTED_MODULE"&&accepted.source_bytes===upper.source.bytes&&accepted.source_sha256===upper.source.sha256&&accepted.object.bytes===upper.object.bytes&&accepted.object.sha256===upper.object.sha256);
 const stages=input.original_upper_receipt.stages.filter(x=>x.module===upper.module);
 check("three-original-successful-stages",stages.length===3&&stages.every(x=>x.status==="PASS"&&x.returncode===0&&!x.interrupted&&!x.timed_out),stages.map(x=>({name:x.name,status:x.status,returncode:x.returncode})));
 check("original-standard-axioms",Object.values(accepted.observed_axioms).every(xs=>xs.every(x=>["propext","Quot.sound","Classical.choice"].includes(x))));
 check("original-exact-Foundation-object",stages.every(x=>x.direct_dependency_bindings["P196.Foundations.LychrelDigitSums"].sha256==="a36f2fafd9f443e52f4a0fcc442f94d2c1d1c9ad2529c696a3682942791f84a4"));
 const map=new Map(dep.accepted_provider_closure.map(x=>[x.module,x])),done=new Set(),active=new Set(),faults=[];
 function visit(m){if(!m.startsWith("P196."))return;if(active.has(m)){faults.push("cycle:"+m);return;}if(done.has(m))return;const r=map.get(m);if(!r){faults.push("missing:"+m);return;}active.add(m);r.imports.forEach(visit);active.delete(m);done.add(m);}
 dep.direct_imports.forEach(visit);
 check("minimal107-provider-closure",map.size===107&&done.size===107&&!faults.length,{modules:map.size,reachable:done.size,faults});
 check("no-pending-import-promoted",dep.pending_dependencies.length===0&&api.status==="SOURCE_ONLY_UNCOMPILED"&&api.native_invocations===0);
 const div=x=>Math.floor(x/10),mod=x=>x%10;
 function nongrowing(word){let states=[{q:[],low:[0],high:[0]}];for(const v of word){const next=[];for(const st of states){const low=st.low[st.low.length-1],high=st.high[st.high.length-1];for(let q=0;q<19;q++)for(let h=0;h<2;h++)if(div(q+h)===high&&mod(q+low)+mod(q+h)===v)next.push({q:st.q.concat(q),low:st.low.concat(div(q+low)),high:st.high.concat(h)});}states=next;}return states.filter(st=>st.q[0]>0);}
 function growing(word){if(!word.length)return[];let states=[];for(let q=1;q<19;q++)if(1+mod(q)===word[0])states.push({q:[q],low:[0,div(q)],high:[1]});for(let i=1;i<word.length;i++){const next=[];for(const st of states){const prev=st.q[st.q.length-1],low=st.low[st.low.length-1],high=st.high[st.high.length-1];for(let q=0;q<19;q++)for(let h=0;h<2;h++)if(div(prev+h)===high&&mod(q+low)+mod(prev+h)===word[i])next.push({q:st.q.concat(q),low:st.low.concat(div(q+low)),high:st.high.concat(h)});}states=next;}const out=[];for(const st of states)for(let h=0;h<2;h++)if(div(st.q[st.q.length-1]+h)===st.high[st.high.length-1])out.push({...st,high:st.high.concat(h)});return out;}
 const rows=[
 {target:[11,8,15,9],q:[5,14,7,4],low:[0,0,1,0,0],high:[0,1,0,0,1]},
 {target:[5,14,7,4],q:[2,17,3,2],low:[0,0,1,0,0],high:[0,1,0,0,0]},
 {target:[2,17,3,2],q:[1,8,11,10],low:[0,0,0,1,1],high:[0,0,1,1,1]}
 ],finite=[];
 for(const row of rows){const ng=nongrowing(row.target),g=growing(row.target);finite.push({target:row.target,nongrowing:ng,growing:g});check("whole-independent-NG-row:"+row.target.join(","),ng.length===1&&equal(ng[0],{q:row.q,low:row.low,high:row.high}),ng);check("whole-independent-G-exclusion:"+row.target.join(","),g.length===0,g);}
 const discarded=nongrowing([11,17,15,9]);check("a1-uses-accepted-five-eighteen",discarded.length===2&&discarded.every(x=>equal(x.q.slice(0,2),[5,18])),discarded);
 const joint=[];for(let x=0;x<19;x++)for(let y=0;y<10;y++)for(let h=0;h<2;h++)for(let i=0;i<2;i++)if(h===div(x+i)&&14===mod(x+1)+mod(14+h)&&7===mod(y+div(x+1))+mod(x+i))joint.push({x,y,h,i});
 check("new-growing-scalar-no-residue",joint.length===0,joint);
 return {schema:"p196-independent-source-observations-v1",status:"SOURCE_REVIEW_NOT_NATIVE_VERIFICATION",passed:checks.filter(x=>x.pass).length,failed:checks.filter(x=>!x.pass).length,checks,independent_finite:finite,discarded_a1:discarded,native_invocations:0,accepted_provider_replays:0};
}
if(typeof module!=="undefined")module.exports={review};
