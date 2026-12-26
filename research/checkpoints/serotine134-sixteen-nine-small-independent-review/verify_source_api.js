function declarations(text){
 const marks=[...text.matchAll(/^(private )?(def|theorem)\s+([A-Za-z0-9_]+)/gm)].map(m=>({start:m.index,private:!!m[1],kind:m[2],name:m[3],prefix:m[0]}));
 return marks.map((m,i)=>{const end=i+1<marks.length?marks[i+1].start:text.indexOf("\n#print axioms",m.start),whole=text.slice(m.start,end<0?text.length:end),a=whole.indexOf(":=");return{...m,end,whole,raw_type:whole.slice(m.prefix.length,a),body:whole.slice(a+2)};});
}
function explicitArguments(raw){
 let i=0,arguments=[];
 while(i<raw.length){while(/\s/.test(raw[i]??""))i++;if(raw[i]!== "(")break;let start=i++,depth=1;for(;i<raw.length&&depth;i++){if(raw[i]==="(")depth++;if(raw[i]===")")depth--;}if(depth)throw Error("unbalanced binder");const body=raw.slice(start+1,i-1),colon=body.indexOf(":");if(colon<0)throw Error("untyped binder");arguments.push(...body.slice(0,colon).trim().split(/\s+/));}
 return arguments;
}
function auditExamples(text){
 const marks=[...text.matchAll(/^example\s*$/gm)],out=[];
 for(let i=0;i<marks.length;i++){const start=marks[i].index+marks[i][0].length,a=text.indexOf(":= by",start),end=i+1<marks.length?marks[i+1].index:text.indexOf("\n#print axioms",a);out.push({raw_type:text.slice(start,a),body:text.slice(a+5,end<0?text.length:end)});}
 return out;
}

function reviewSixteenNine(i,H,P){
 const out=[], add=(name,pass,details)=>out.push({name,pass:!!pass,...(details===undefined?{}:{details})});
 const n=s=>s.replace(/\s+/g,""),eq=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 const src=i.inputs.source.content,aud=i.inputs.audit.content,api=JSON.parse(i.inputs.api.content);
 const reuse=JSON.parse(i.inputs["correction_REUSE_AND_DEPENDENCY_BINDINGS.json"].content);
 const ds=P.declarations(src),pubs=ds.filter(x=>!x.private),pub=pubs[0],examples=P.auditExamples(aud);
 const byName=Object.fromEntries(ds.map(d=>[d.name,d])),fqn=i.expected.module+"."+i.expected.endpoint;
 for(const [name,f] of Object.entries(i.inputs)){
  if(typeof f?.content!=="string"||["directory","pair_metadata","final_metadata"].includes(name))continue;
  const h=H(f.content);
  add("actual Git identity: "+name,h.git_blob===(f.reported_git||f.sha));
  if(f.pin)add("actual UTF-8/SHA identity: "+name,eq(h,f.pin));
 }
 for(const role of ["source","audit"]){
  const actual=H(i.inputs[role].content),expected=api[role];
  add(role+" full claimed pin",actual.bytes===expected.bytes&&actual.sha256===expected.sha256&&actual.git_blob===(expected.git_blob||expected.git_blob_sha1));
  add(role+" paired origin",i.inputs[role].commit===i.identity.pair&&expected.commit===i.identity.pair&&i.inputs[role].path===expected.path);
 }
 add("26 declarations / 25 private / one public",ds.length===26&&pubs.length===1&&ds.filter(x=>x.private).length===25);
 add("exact public FQN",pub?.name===i.expected.endpoint&&eq(api.endpoints,[fqn])&&api.module===i.expected.module);
 add("Foundation-only import",eq(src.match(/^import .+$/gm),["import P196.Foundations.LychrelDigitSums"]));
 add("audit imports only the current module",eq(aud.match(/^import .+$/gm),["import "+i.expected.module]));
 const options=["set_option autoImplicit false","set_option Elab.async false","set_option maxRecDepth 100000","set_option maxHeartbeats 4000000"];
 add("source options exact",eq(src.match(/^set_option .+$/gm),options));
 add("audit options exact",eq(aud.match(/^set_option .+$/gm),options));
 add("one matching namespace",src.includes("namespace "+i.expected.module+"\n")&&src.trimEnd().endsWith("end "+i.expected.module));
 add("no placeholders, new axioms or native tactic",!/\bsorry\b|\badmit\b|\baxiom\b|\bunsafe\b|native_decide|sorryAx|implemented_by|extern|run_tac/.test(src+"\n"+aud));
 add("no Global import or proof call",!src.includes("Actual196OuterOneGlobal")&&!src.includes("actual196_outer_one_tail"));
 add("one full imported audit example",examples.length===1);
 add("raw public/audit equality",examples[0]?.raw_type===pub?.raw_type);
 add("raw/trim type byte lengths",H(pub.raw_type).bytes===3408&&H(pub.raw_type.trim()).bytes===3402);
 for(const [map,raw] of [["full_public_types",false],["full_expanded_types",false],["raw_public_types",true],["raw_expanded_types",true]]){
  add("exact "+map,eq(Object.keys(api[map]||{}),[fqn])&&api[map][fqn]===(raw?pub.raw_type:pub.raw_type.trim()));
 }
 const args=P.explicitArguments(pub.raw_type);
 add("all eleven callers in order",eq(args,i.expected.argument_order)&&args.length===11);
 add("API caller maps exact",api.explicit_argument_counts[fqn]===11&&eq(api.argument_order[fqn],args));
 add("literal complete imported caller application",n(examples[0].body)==="exact"+fqn+i.expected.argument_order.join(""));
 const command="#print axioms "+fqn;
 add("one ordered source axiom command",eq(src.match(/^#print axioms .+$/gm),[command]));
 add("one ordered audit axiom command",eq(aud.match(/^#print axioms .+$/gm),[command]));
 add("source axiom command inside namespace",src.indexOf(command)>src.indexOf("namespace "+i.expected.module)&&src.indexOf(command)<src.indexOf("\nend "+i.expected.module));
 const rowFields=[];
 for(const row of i.expected.rows){
  const w=row.width,c=`(columnSum ${row.name} ${w})`,dest=`columnSum ${row.parent} ${row.parent_width} i`;
  const fields=[
   `Canonical (orbit 196 (${row.time})) ${row.name} ${w}`,
   `Admissible ${w} ${c}`,
   `carry ${c} ${w} = ${row.clock}`,
   `nextWidth ${c} ${w} = ${row.parent_width}`,
   `(∀ i : Nat, i < ${row.parent_width} → nextColumns ${c} ${w} i = ${dest})`,
   `[${[0,1,2].map(j=>c+" "+j).join(",")}] = [${row.prefix.join(",")}]`,
   `[${[0,1,2,3].map(j=>"carry "+c+" "+j).join(",")}] = [${row.low.join(",")}]`,
   `[${[0,1,2,3].map(j=>"carry "+c+" "+(j===0?w:`(${w}-${j})`)).join(",")}] = [${row.high.join(",")}]`
  ];
  for(let j=0;j<fields.length;j++)add(row.name+" history field "+(j+1),n(pub.raw_type).includes(n(fields[j])));
  rowFields.push(...fields);
 }
 const expectedHeader="(k W u : Nat) (d : Nat → Nat) (hk : 5 ≤ k) (hcanon : Canonical (orbit 196 k) d W) (hW : 4 ≤ W) (hu : u ≤ 7) (h0 : columnSum d W 0 = 16) (h1 : columnSum d W 1 = 9) (h2 : columnSum d W 2 = u) : ";
 const expectedType=expectedHeader+"7 ≤ W ∧ ∃ r s t v z : Nat → Nat, ∃ h : Nat, h ≤ 1 ∧ "+rowFields.join(" ∧ ");
 add("independently specified whole type including all 40 fields",n(pub.raw_type)===n(expectedType));
 add("exact 40 field construction order",n(pub.body).includes(n("exact ⟨hW7,r,s,t,v,z,carry (columnSum z (W-1)) ((W-1)-3),hh,"+i.expected.final_field_names.join(",")+"⟩")));
 add("five explicit actual predecessor calls",(pub.body.match(/\bactual_predecessor\b/g)||[]).length===5);
 const calls=[
  "actual_predecessor k W d (by omega) hcanon hW5",
  "actual_predecessor (k-1) W r (by omega) hr hW5",
  "actual_predecessor (k-2) W s (by omega) hs hW5",
  "actual_predecessor (k-3) W t (by omega) ht hW5",
  "actual_predecessor (k-4) W v (by omega) hv hW5"
 ];
 calls.forEach((s,j)=>add("SAME actual predecessor call "+(j+1),n(pub.body).includes(n(s))));
 add("all five profiles on those witnesses",i.expected.rows.every(x=>(pub.body.match(new RegExp("\\b"+x.profile+"\\b","g"))||[]).length===1));
 add("five named width equalities selected explicitly",eq([...pub.body.matchAll(/\bsubst\s+(\w+)/g)].map(m=>m[1]),["hLW","hNW","hPW","hQW","hRW"]));
 for(let j=2;j<=5;j++)add("actual time transport "+j,n(pub.body).includes(n(`have htime${j} : (k-${j-1})-1 = k-${j} := by omega`)));
 add("caller width four excluded before adapter",pub.body.indexOf("have hW5")<pub.body.indexOf("actual_predecessor")&&n(pub.body).includes(n("have hs := columnSum_symmetric d W 1 (by omega)"))&&n(pub.body).includes(n("rw [hi,h1,h2] at hs")));
 add("small quotient bound retained",n(pub.body).includes(n("have huQuarter : u/4 ≤ 1 := by omega")));
 add("final grower width equality from actual clock",n(pub.body).includes(n("have hRplus : R+1 = W := by"))&&n(pub.body).includes(n("if_neg (by omega : carry (columnSum z R) R ≠ 0)")));
 add("final width four reflection on SAME z",n(pub.body).includes(n("have hsym := haz.2.2.2.1 1 (by omega)"))&&n(pub.body).includes(n("rw [hi,hz1,hz2] at hsym")));
 add("final width five odd center on SAME z",n(pub.body).includes(n("have heven := haz.2.2.2.2 2 (by omega) (by omega)"))&&n(pub.body).includes(n("rw [hz2] at heven")));
 add("final free displayed bit equals actual reflected cut",n(pub.body).includes(n("have hh : carry (columnSum z (W-1)) ((W-1)-3) ≤ 1 :="))&&n(pub.body).includes(n("carry_bounded (columnSum z (W-1)) (W-1) haz.2.2.1")));
 const donors=reuse.literal_helpers;
 add("twelve unique exact donor declarations",donors.length===12&&new Set(donors.map(x=>x.name)).size===12);
 add("eight donors from ThreeFour",donors.filter(x=>x.origin.commit==="48bdf86b186e0bd1fe66c1de04732a24f4b76ac4").length===8);
 const donorInputs=["donor_three_four_four","donor_eleven_one","donor_g14","donor_outer_one"].map(k=>i.inputs[k]);
 for(const d of donors){
  const file=donorInputs.find(f=>f.commit===d.origin.commit&&f.path===d.origin.path);
  const declared=file&&P.declarations(file.content).find(x=>x.name===d.name);
  const p=H(file?.content||"");
  add("donor source pin "+d.name,!!file&&p.bytes===d.origin.bytes&&p.sha256===d.origin.sha256&&p.git_blob===(d.origin.git_blob||d.origin.git_blob_sha1||d.origin.api_git_blob));
  add("donor full declaration identity "+d.name,declared?.whole===byName[d.name]?.whole&&declared?.whole===d.full_declaration);
  const h=H(byName[d.name]?.whole||"");
  add("donor declaration hash "+d.name,h.bytes===d.bytes&&h.sha256===d.sha256&&h.git_blob===d.git_blob_sha1);
 }
 add("complete source reconstructed exactly",JSON.parse(i.inputs.assembly.content).segments.map(x=>x.text).join("")===src);
 add("copied donor sequence is the first twelve declarations",eq(ds.slice(0,12).map(x=>x.name),donors.map(x=>x.name)));
 add("only eight new scalar proofs",eq(ds.slice(12,20).map(x=>x.name),i.expected.scalar_names));
 add("only five new local profiles",eq(ds.slice(20,25).map(x=>x.name),i.expected.rows.map(x=>x.profile)));
 const scalarTypes={
  ng_zero_zero:"(x y a b : Nat) (hn : NgCell x 0 0 y a b) : x = y/2 ∧ a = 0 ∧ b = y%2",
  ng_zero_one_small:"(x u a b : Nat) (_huBound : u ≤ 7) (hn : NgCell x 0 1 u a b) : x = 10+u/2 ∧ a = 1 ∧ b = u%2",
  ng_eight_four_third:"(x u a b : Nat) (_huBound : u ≤ 7) (hn : NgCell x 0 0 (10+u/2) a b) : x = 5+u/4 ∧ a = 0 ∧ b = (u/2)%2",
  ng_five_six_third:"(x t a b : Nat) (_htBound : t ≤ 1) (hn : NgCell x 0 0 (5+t) a b) : x = 2+t ∧ a = 0 ∧ b = 1-t",
  ng_two_three_third:"(x t a b : Nat) (_htBound : t ≤ 1) (hn : NgCell x 0 1 (2+t) a b) : x = 11 ∧ a = 1 ∧ b = t",
  growing_second_floor_thirteen_seventeen:"(x lo h q : Nat) (_hh : h ≤ 1) (hq : q = 13 ∨ q = 17) : q-10 ≤ (x+lo)%10 + (q+h)%10",
  growing_second_zero_remainder:"(x a h b q : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hh : h ≤ 1) (_hb : b ≤ 1) (hq : q = 10 ∨ q = 11) (_hl : a = (x+1)/10) (_hback : h = (x+b)/10) (_hout : (x+1)%10 + (q+h)%10 = q-10) : x = 9 ∧ a = 1 ∧ h = 0 ∧ b = 0",
  growing_one_zero_eleven_third:"(x a h : Nat) (_hx : x ≤ 18) (_ha : a ≤ 1) (_hh : h ≤ 1) (_hl : a = (x+1)/10) (_hback : 0 = (x+h)/10) (_hout : (x+1)%10 + 9 = 11) : x = 1 ∧ a = 0"
 };
 for(const [name,type] of Object.entries(scalarTypes))add("complete new scalar signature "+name,n(byName[name]?.raw_type||"")===n(type));
 add("bit normalization explicitly splits q and reflected h",n(byName.growing_second_zero_remainder.body).includes(n("rcases hq with rfl | rfl <;> rcases hhcase with rfl | rfl"))&&n(byName.growing_second_zero_remainder.body).includes(n("Nat.reduceMod,Nat.reduceSub")));
 add("scalar conjunction leaves explicit",i.expected.scalar_names.filter(x=>x!=="growing_second_floor_thirteen_seventeen").every(x=>byName[x].body.includes("refine ⟨")));
 add("corrected explicit carry-one equality preserved",n(byName.growing_outer_at_most_ten.body).includes(n("have ht : carry p 1 = p 0 / 10 := by simp only [carry, Nat.add_zero]")));
 add("NG head one excludes only the generic nongrowing case",byName.incoming_one_zero_eleven.body.includes("(nongrowing_impossible p L ha hn h0).elim"));
 const foundation=i.inputs.foundation;
 add("actual Foundation source accepted identity",foundation.pin.bytes===218799&&foundation.pin.sha256==="ca5f46523b7cff02c00918b6466a97963087b499fb5f184232b8b3d806dc0b57"&&foundation.pin.git_blob==="8a865176625283648a8a20dd2411ed77670eb0a2");
 const foundationNames=["columnSum_symmetric","carry_bounded","folded_carry_transition","next_column_overflow_outer","next_column_no_overflow","folded_emission_no_overflow","folded_emission_overflow","folded_delay_update","representation_next","canonical_exists","value_injective"];
 for(const name of foundationNames)add("Foundation API present "+name,new RegExp("^theorem\\s+"+name+"\\b","m").test(foundation.content));
 const correction=JSON.parse(i.inputs["correction_DOCUMENTARY_COUNT_CORRECTION.json"].content);
 const old=JSON.parse(i.inputs.reuse.content),changed=JSON.parse(i.inputs["correction_REUSE_AND_DEPENDENCY_BINDINGS.json"].content);
 const restored=JSON.parse(JSON.stringify(changed));restored.three_four_native_status.scope=old.three_four_native_status.scope;
 add("documentary correction only the stale count field",eq(restored,old)&&correction.before===old.three_four_native_status.scope&&correction.after===changed.three_four_native_status.scope);
 add("documentary correction current exact pair",correction.unchanged_pair===i.identity.pair&&!correction.source_changed&&!correction.audit_changed);
 add("documentary correction full frames reversible",correction.frames.every(f=>f.inverse.before===f.after&&f.inverse.after===f.before));
 const rf=correction.frames.find(f=>f.path.endsWith("/REUSE_AND_DEPENDENCY_BINDINGS.json"));
 add("documentary reuse full before/after actual bytes",rf.before===i.inputs.reuse.content&&rf.after===i.inputs["correction_REUSE_AND_DEPENDENCY_BINDINGS.json"].content);
 const mf=correction.frames.find(f=>f.path.endsWith("/INPUT_MANIFEST.json"));
 add("manifest correction full before/after actual bytes",mf.before===i.inputs.original_manifest.content&&mf.after===i.inputs["correction_INPUT_MANIFEST.json"].content);
 const priorManifest=JSON.parse(i.inputs.original_manifest.content),newManifest=JSON.parse(i.inputs["correction_INPUT_MANIFEST.json"].content);
 const manifestRestored=JSON.parse(JSON.stringify(newManifest));
 const reusePath=i.identity.prefix+"/REUSE_AND_DEPENDENCY_BINDINGS.json";
 const oldReusePin=priorManifest.documentary_files.find(f=>f.path===reusePath);
 const newReusePin=newManifest.documentary_files.find(f=>f.path===reusePath);
 manifestRestored.documentary_files[manifestRestored.documentary_files.findIndex(f=>f.path===reusePath)]=oldReusePin;
 add("manifest changes only corrected reuse identity",eq(manifestRestored,priorManifest));
 const currentReuseHash=H(i.inputs["correction_REUSE_AND_DEPENDENCY_BINDINGS.json"].content);
 add("corrected reuse manifest pin exact",newReusePin.bytes===currentReuseHash.bytes&&newReusePin.sha256===currentReuseHash.sha256&&newReusePin.git_blob_sha1===currentReuseHash.git_blob);
 add("metadata correction compare only three documentary paths",!i.correction_compare.too_large&&eq(i.correction_compare.files.map(f=>f.filename.split("/").pop()).sort(),["DOCUMENTARY_COUNT_CORRECTION.json","INPUT_MANIFEST.json","REUSE_AND_DEPENDENCY_BINDINGS.json"].sort()));
 add("author nine static checks remain distinct",JSON.parse(i.inputs.author_checks.content).checks_passed===9&&JSON.parse(i.inputs.author_checks.content).checks_failed===0);
 add("no census or native claim in the author record",reuse.new_scalar_census_executions===0&&reuse.repeated_accepted_scalar_executions===0&&reuse.native_acceptance===false);
 add("prior symbolic assistance explicitly disclosed",i.prior_participation.earlier_symbolic_assistance===true&&i.prior_participation.source_or_audit_authorship===false);
 add("review operations remain static",Object.values(i.operations).every(x=>x===0));
 return {checks_passed:out.filter(x=>x.pass).length,checks_failed:out.filter(x=>!x.pass).length,checks:out,failures:out.filter(x=>!x.pass),module:i.expected.module,endpoints:[fqn],argument_order:{[fqn]:args},raw_public_types:{[fqn]:pub.raw_type},full_public_types:{[fqn]:pub.raw_type.trim()},raw_audit_types:{[fqn]:examples[0].raw_type},public_type_bytes:{raw:H(pub.raw_type).bytes,trim:H(pub.raw_type.trim()).bytes},same_history_rows:i.expected.rows,field_count:rowFields.length,new_scalar_names:i.expected.scalar_names,donor_count:donors.length};
}
