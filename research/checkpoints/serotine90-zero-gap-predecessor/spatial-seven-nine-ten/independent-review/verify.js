function verifySpatial7910Independent(input){
 const U=Function(input.packet.byte_utility.body+";return P196RawDataBytes;")(),checks=[];
 function ck(name,pass){if(!pass)throw Error("FAILED "+name);checks.push({name,status:"PASS"});}
 const id=s=>U.rawIdentity(U.utf8Encode(s));
 const pin=r=>({bytes:r.bytes,computed_git_blob:r.computed_git_blob??r.git_blob,sha256:r.sha256});
 function eq(a,b){if(a===b)return true;if(!a||!b||typeof a!=="object"||typeof b!=="object")return false;const ak=Object.keys(a).sort(),bk=Object.keys(b).sort();return ak.length===bk.length&&ak.every((k,i)=>k===bk[i]&&eq(a[k],b[k]));}
 function hash(name,body,record){ck(name,eq(id(body),pin(record)));}
 function code(raw){
  let depth=0,out="",i=0;
  while(i<raw.length){if(raw.slice(i,i+2)==="/-"){depth++;i+=2;}else if(depth&&raw.slice(i,i+2)==="-/"){depth--;i+=2;}else if(depth){i++;}else if(raw.slice(i,i+2)==="--"){while(i<raw.length&&raw[i]!=="\n")i++;}else{out+=raw[i++];}}
  ck("balanced Lean comments "+id(raw).computed_git_blob,depth===0);return out;
 }
 const v=input.packet,files=Object.fromEntries(v.files.map(x=>[x.path,x])),kind=k=>v.files.find(x=>x.kind===k);
 const api=JSON.parse(kind("api").body),types=JSON.parse(kind("types").body),closure=JSON.parse(kind("closure").body),inv=JSON.parse(v.inverse.body),corr=JSON.parse(v.correction.body);
 hash("complete author input",input.packet_raw,input.packet_record);
 ck("packet object matches full input",eq(JSON.parse(input.packet_raw),v));
 ck("input frozen",input.packet_record.computed_git_blob==="dbb95abc5afc1066c978529cc26cdec50c091cbb");
 hash("byte utility",v.byte_utility.body,v.byte_utility.identity);
 ck("exact byte utility",v.byte_utility.identity.computed_git_blob==="1d78ea55b85fed2cc301e3a398b0a5569ad07dfa");
 ck("all nine complete files",v.files.length===9&&Object.keys(files).length===9);
 for(const f of v.files)hash("selected "+f.kind,f.body,f);
 hash("Foundation complete body",v.foundation.body,v.foundation);
 ck("Foundation source exact",v.foundation.computed_git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 hash("full creation inverse",v.inverse.body,v.inverse.identity);
 hash("four-case correction evidence",v.correction.body,v.correction.identity);
 ck("frozen inverse",v.inverse.identity.computed_git_blob==="2ca08d0c0045c296e9be2d28833c7dff933b8591");
 ck("two exact endpoint arities",eq(api.scope,{new_modules:2,full_endpoints:2,explicit_arguments:9,arities:[9,0]}));
 const main=files[api.targets[0].source.path].body,example=files[api.targets[1].source.path].body;
 ck("exact selected source pins",api.targets[0].source.computed_git_blob==="8365a45421f3f4a6541142c290f9c481a202d458"&&api.targets[1].source.computed_git_blob==="56fa57825e49ad2aeb271f8f080a63ada4e7bb3c");
 ck("exact selected audit pins",api.targets[0].audit.computed_git_blob==="a950288f604f1985e57e0dfbf9a7ebf030f76125"&&api.targets[1].audit.computed_git_blob==="4157fb49083453eff29c86eb2906f596550c432d");
 for(const [i,t]of api.targets.entries()){
  const src=files[t.source.path].body,aud=files[t.audit.path].body,c=code(src),a=code(aud);
  ck("complete public header "+i,src.includes(t.full_header+" := by"));
  ck("entire full audit header "+i,aud.includes(t.full_header.replace(/^theorem\s+\S+/,"example")+" := by"));
  ck("complete public type metadata "+i,types.full_types[i].header===t.full_header&&types.full_types[i].result===t.full_result);
  ck("single public theorem "+i,[...c.matchAll(/^theorem\s+/gm)].length===1);
  ck("sole Foundation import "+i,eq([...c.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),["P196.Foundations.LychrelDigitSums"]));
  ck("audit sole selected module "+i,eq([...a.matchAll(/^import (\S+)$/gm)].map(m=>m[1]),[t.module]));
  ck("source flags "+i,c.includes("set_option autoImplicit false")&&c.includes("set_option Elab.async false")&&c.includes("set_option maxRecDepth 100000")&&c.includes("set_option maxHeartbeats 4000000"));
  ck("no added trust command "+i,!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(c));
  ck("both axiom print requests "+i,c.includes("#print axioms "+t.public_name.split(".").pop())&&a.includes("#print axioms "+t.public_name));
  ck("full argument application "+i,a.replace(/\s/g,"").includes(("exact "+(i===0?"@":"")+t.public_name+(i===0?" q L i hq hi hNG h0 h1 h2":"")).replace(/\s/g,"")));
 }
 ck("exact original nine caller arguments",eq(api.targets[0].arguments,["q","L","i","hq","hi","hNG","h0","h1","h2"])&&api.targets[0].full_header.startsWith("theorem nongrowing_spatial_seven_nine_ten_predecessors\n    (q : Nat → Nat) (L i : Nat)\n    (hq : Admissible L q)\n    (hi : i+2 < L)\n    (hNG : carry q L = 0)\n    (h0 : nextColumns q L i = 7)\n    (h1 : nextColumns q L (i+1) = 9)\n    (h2 : nextColumns q L (i+2) = 10) :"));
 ck("closed counterexample no supplied assumption",api.targets[1].arity===0&&api.targets[1].arguments.length===0&&api.targets[1].full_header.startsWith("theorem admissible_seven_nine_ten_outside_four_cases :"));
 ck("all eight actual carries bounded",(main.match(/:= carry_bounded q L hq\.2\.2\.1/g)||[]).length===8);
 ck("all three actual coefficients bounded",["have bQ0 := hq.2.2.1 i (by omega)","have bQ1 := hq.2.2.1 (i+1) (by omega)","have bQ2 := hq.2.2.1 (i+2) (by omega)"].every(s=>main.includes(s)));
 ck("room reaches final low carry",main.includes("carry_bounded q L hq.2.2.1 (i+3) (by omega)"));
 ck("three physical cells used once",(main.match(/same_nongrowing_cell_balance q L/g)||[]).length===3);
 ck("nine explicit change normalizations",(main.match(/^  change /gm)||[]).length===9);
 for(let j=0;j<3;j++){
  const idx=j===0?"i":"(i+"+j+")",next="(i+"+(j+1)+")",low="hLow"+(j+1),high="hHigh"+j,emit="hEmit"+j;
  ck("actual low recurrence cell"+j,main.includes("change carry q "+next+" = (q "+idx+" + carry q "+idx+") / 10 at "+low));
  ck("actual reflected recurrence cell"+j,main.includes("change carry q (L-"+idx+") = (q "+idx+" + carry q (L-"+next+")) / 10 at "+high));
  ck("actual emission cell"+j,main.includes("change nextColumns q L "+idx+" + 10 * (carry q "+next+" + carry q (L-"+idx+")) =\n    2 * q "+idx+" + carry q "+idx+" + carry q (L-"+next+") at "+emit)&&main.includes("rw [h"+j+"] at "+emit));
 }
 const expected=[
 {a:0,b:0,coeff:[3,9,15],low:[0,0,0,1],high:[0,1,1,0]},
 {a:0,b:0,coeff:[3,14,14],low:[0,0,1,1],high:[0,1,1,1]},
 {a:0,b:1,coeff:[13,14,4],low:[0,1,1,0],high:[1,1,0,1]},
 {a:1,b:0,coeff:[3,4,15],low:[1,0,0,1],high:[0,0,1,0]},
 {a:1,b:1,coeff:[13,4,5],low:[1,1,0,0],high:[1,0,0,0]},
 {a:1,b:1,coeff:[13,9,4],low:[1,1,1,0],high:[1,0,0,1]}
 ];
 const arrays=[...api.targets[0].full_result.matchAll(/=\s*\[([0-9,]+)\]/g)].map(m=>m[1].split(",").map(Number));
 ck("all18 complete result arrays",eq(arrays,expected.flatMap(r=>[r.coeff,r.low,r.high])));
 ck("six alternatives exactly",(api.targets[0].full_result.match(/ ∨/g)||[]).length===5);
 ck("both equal-state middle9 cases retained",(main.match(/by_cases hNine : q \(i\+1\) = 9/g)||[]).length===2);
 ck("four initial actual bit states",main.includes("rcases hLowCases with hA | hA")&&(main.match(/rcases hHighCases with hB \| hB/g)||[]).length===2);
 const starts=[...main.matchAll(/have hState :/g)].map(m=>m.index),proofOrder=[0,1,2,3,5,4];
 ck("six source branch proofs",starts.length===6);
 for(let b=0;b<6;b++){
  const row=expected[proofOrder[b]],block=main.slice(starts[b],b+1<6?starts[b+1]:main.indexOf("#print axioms"));
  ck("complete branch scalars "+b,block.includes("q i = "+row.coeff[0]+" ∧ q (i+1) = "+row.coeff[1]+" ∧ q (i+2) = "+row.coeff[2])&&row.low.slice(1).every((x,j)=>block.includes("carry q (i+"+(j+1)+") = "+x))&&row.high.slice(1).every((x,j)=>block.includes("carry q (L-(i+"+(j+1)+")) = "+x)));
  ck("branch disjunction constructor "+b,(block.match(/apply Or\.inr/g)||[]).length===proofOrder[b]&&(block.match(/apply Or\.inl/g)||[]).length===(proofOrder[b]===5?0:1));
  ck("branch full lists use same actual bits "+b,block.includes("by simp only [hq0,hq1,hq2]")&&block.includes("by simp only [hA,hl1,hl2,hl3]")&&block.includes("by simp only [hB,hh1,hh2,hh3]"));
 }
 for(const [n,r]of expected.entries()){
  const c=r.low[2];
  ck("closed analytic parametrization row"+n,eq(r.coeff,[3+10*r.b,9-5*r.a+5*c,15-10*r.b-c])&&eq(r.low,[r.a,r.b,c,1-r.b])&&eq(r.high,[r.b,1-r.a,1-r.b,c])&&(r.a===r.b||(r.a===0&&r.b===1?c===1:c===0)));
  for(let j=0;j<3;j++)ck("fixed physical cell row"+n+"/"+j,Math.floor((r.coeff[j]+r.low[j])/10)===r.low[j+1]&&Math.floor((r.coeff[j]+r.high[j+1])/10)===r.high[j]&&[7,9,10][j]+10*(r.low[j+1]+r.high[j])===2*r.coeff[j]+r.low[j]+r.high[j+1]);
 }
 ck("correction keeps all six exact profiles",eq(corr.true_necessary_local_rows.map(r=>({a:r.a,b:r.b,coeff:r.coeff,low:r.low,high:r.high})),expected));
 ck("two omitted9 branches identified",eq(corr.missing_rows.map(r=>r.coeff),[[3,9,15],[13,9,4]]));
 const q=[3,9,15,0,15,9,3],carry=[0];for(const x of q)carry.push(Math.floor((x+carry.at(-1))/10));
 const digits=q.map((x,j)=>(x+carry[j])%10),out=digits.map((x,j)=>x+digits[6-j]);
 ck("fixed finite admissibility",q.length===7&&q[0]>0&&q.every((x,j)=>x<=18&&x===q[6-j])&&q[3]%2===0);
 ck("fixed finite carry vector",eq(carry,[0,0,0,1,0,1,1,0]));
 ck("fixed finite nongrowth and room",carry[7]===0&&0+2<7);
 ck("fixed output complete vector",eq(out,[7,9,10,2,10,9,7]));
 ck("finite triple outside all four old alternatives",corr.four_case_proposal.length===4&&!corr.four_case_proposal.some(t=>eq(t,q.slice(0,3))));
 ck("finite support definition exact",example.includes(api.definitions[0].full_definition)&&api.definitions[0].full_definition==="def counterexampleColumns (i : Nat) : Nat := [3,9,15,0,15,9,3].getD i 0");
 ck("all finite indices0 through6 covered twice",(example.match(/j = 0 ∨ j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 ∨ j = 5 ∨ j = 6/g)||[]).length===2);
 ck("finite center derived internally",example.includes("intro j hj hCenter")&&example.includes("have hIndex : j = 3 := by omega\n      subst j\n      decide"));
 ck("closed ground proofs ordinary decide",example.includes("all_goals decide")&&example.includes("exact ⟨hAdmissible, by decide, by decide, by decide, by decide, by decide, by decide⟩"));
 ck("Admissible exact five fields",v.foundation.body.includes("0 < L ∧ 0 < q 0 ∧ (∀ i, i < L → q i ≤ 18) ∧\n  (∀ i, i < L → q i = q (L - 1 - i)) ∧\n  (∀ i, i < L → i = L - 1 - i → q i % 2 = 0)"));
 ck("Foundation boundedcarry full input",v.foundation.body.includes("theorem carry_bounded (q : Nat → Nat) (L : Nat)\n    (hq : ∀ i, i < L → q i ≤ 18) :\n    ∀ i, i ≤ L → carry q i ≤ 1"));
 ck("Foundation physical reflected transition",v.foundation.body.includes("carry q (L - i) = (q i + carry q (L - 1 - i)) / 10"));
 ck("Foundation actual nongrowing emission",v.foundation.body.includes("nextColumns q L i + 10 * (carry q (i + 1) + carry q (L - i)) =\n      2 * q i + carry q i + carry q (L - 1 - i)"));
 ck("helper reuses actual symmetry and nongrowth",main.includes("folded_carry_transition u U i hi hu.2.2.2.1")&&main.includes("next_column_no_overflow u U i hi hu.2.2.2.1 hNG"));
 ck("helper exact Nat reflection normalization",main.includes("have hIndex : U-1-i = U-(i+1) := by omega\n")&&main.includes("rw [hIndex] at hHigh hEmit"));
 ck("nine entire creations",inv.creations.length===9&&inv.counts.complete_creations===9);
 for(const [i,c]of inv.creations.entries()){
  hash("creation before"+i,c.before,c.before_identity);hash("creation after"+i,c.after,c.after_identity);
  ck("creation full source and inverse"+i,c.before===""&&c.origin===""&&c.after===files[c.path].body&&c.after.slice(c.after.length)===c.before);
 }
 ck("two whole header transforms",inv.header_transforms.length===2);
 for(const [i,h]of inv.header_transforms.entries()){
  ck("header forward and reverse"+i,h.source_header.replace(h.edit.before,h.edit.after)===h.audit_header&&h.audit_header.replace(h.edit.after,h.edit.before)===h.source_header);
  ck("literal source and audit boundaries"+i,files[h.source_path].body.includes(h.source_header+h.source_boundary)&&files[h.audit_path].body.includes(h.audit_header+h.audit_boundary));
 }
 ck("one literal provenance copy",inv.literal_copies.length===1);
 const copy=inv.literal_copies[0];hash("whole helper donor",copy.donor.body,copy.donor.identity);
 ck("helper donor frozen6a15",copy.donor.identity.computed_git_blob==="6a15c7442fd763eda6f36d9e4be8391eb83ba2dc");
 ck("helper full source and target spans",copy.donor.body.slice(copy.donor.start,copy.donor.start+copy.characters)===copy.text&&files[copy.target.path].body.slice(copy.target.start,copy.target.start+copy.characters)===copy.text);
 ck("helper provenance adds no import",closure.copy_provenance_only[0].imported===false);
 ck("complete minimal source cone",closure.project_nodes===3&&closure.nodes.length===3&&closure.project_edges===2&&closure.edges.length===2&&closure.edges.every(e=>e.to==="P196.Foundations.LychrelDigitSums"));
 ck("no claimed binary authority",closure.reuse_only[0].object===null&&api.native===null&&api.runtime===null&&api.base_commit===null);
 ck("no extra caller or actual196 assertion",inv.mathematical_reuse.caller_restriction_added===false&&api.qualification.includes("No actual196 occurrence")&&corr.qualification.includes("not asserted to occur"));
 hash("author index",input.author_index.body,input.author_index.record);
 hash("author notes",input.author_notes.body,input.author_notes.record);
 hash("author verifier",input.author_verifier.body,input.author_verifier.record);
 hash("author results",input.author_checks.body,input.author_checks.record);
 const ai=JSON.parse(input.author_index.body),ac=JSON.parse(input.author_checks.body);
 ck("author197 exact recorded results",ac.status==="PASS"&&ac.check_count===197&&ac.failed_count===0&&input.author_reproduction.status==="EXACT_SINGLE_REPRODUCTION");
 const pool=new Map(v.files.map(f=>[f.computed_git_blob,f.body]));
 for(const x of [v.inverse,v.correction,input.author_notes,input.author_index,input.author_verifier,input.author_checks,{body:input.packet_raw,record:input.packet_record}]){
  const rec=x.identity??x.record;pool.set(rec.computed_git_blob,x.body);
 }
 ck("sixteen publication paths including index",ai.publication_rows.length===15&&new Set(ai.publication_rows.map(r=>r.path)).size===15);
 for(const r of ai.publication_rows){const body=pool.get(r.git_blob);ck("publication exact "+r.path.split("/").at(-1),typeof body==="string"&&eq(id(body),pin(r)));}
 ck("no runtime activation metadata",ai.native===null&&ai.runtime===null&&ai.base_commit===null&&ai.activation===null);
 return {schema:"p196-spatial-seven-nine-ten-independent-checks-v1",status:"PASS_SOURCE_ONLY_NO_LEAN_EXECUTION",check_count:checks.length,checks,scope:{new_modules:2,full_endpoints:2,arities:[9,0],arguments:9},six_correlated_profiles:expected,counterexample:{q,carry,output:out},current_native_acceptance:false,provider_native_ref_actions:0,local_verification:"Only six stated rows and one fixed finite witness; no independent scan or new candidate enumeration."};
}
