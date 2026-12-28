function buildGrowingOneDURJoin(I) {
 "use strict";
 const {H,U}=new Function(I.utility+"return {H,U};")();
 for(const k of ["range","range_audit","range_peer","free"])if(H.textPin(I[k].raw).git_blob!==I[k].pin.git_blob)throw Error("input pin "+k);
 function inject(j,n,body){let t=j===n-1?body:"Or.inl "+body;for(let a=0;a<j;a++)t="Or.inr ("+t+")";return t;}
 const proofStart="  have hRange := NongrowingOneOneFutureRange.nongrowing_one_one_zero_reflected_range\n"+
 "    d u r N i hd hu hr hRoom.2 ⟨hDNG,hUNG⟩ ⟨hDU,hUR⟩ hDURLow hDURBack\n"+
 "  have hA := GrowingOneFreeFutureBacks.growing_one_free_future_ports\n"+
 "    q s v w N i hq hs hv hw hRoom hQGrow hSNG hVNG hQS hSV hVW\n"+
 "    hQPrevious hQSVLow hQWBack hGuard\n"+
 "  have hDB := back_bit d N (i+1) hd\n"+
 "  have hUB := back_bit u N (i+1) hu\n"+
 "  have hRB := back_bit r N (i+1) hr\n"+
 "  have hQB := back_bit q N i hq\n"+
 "  have hDOptions : backCarry d N (i+1)=0 ∨ backCarry d N (i+1)=1 := by omega\n"+
 "  have hUOptions : backCarry u N (i+1)=0 ∨ backCarry u N (i+1)=1 := by omega\n"+
 "  have hROptions : backCarry r N (i+1)=0 ∨ backCarry r N (i+1)=1 := by omega\n"+
 "  have hQOptions := hA.2.2.2.1\n"+
 "  have hQShape := hA.2.2.2.2.2.1\n"+
 "  have hQLower := column_equation q i\n"+
 "  rw [hQSVLow.1] at hQLower\n"+
 "  have hRQBalance := nongrowing_balance r N i hr hRoom.2 hRNG\n"+
 "  rw [hRQ,hDURLow.2.2,hDURBack.2.2,hRange.2.2.2.2.1] at hRQBalance\n"+
 "  have hRQExact : q i=2*r i+backCarry r N (i+1) := by omega\n";
 let proof=proofStart+"  have hDURQ : "+I.dur_type+" := by\n"+
 "    clear hA hQShape hQLower hQB\n"+
 "    rcases hRange.2.2.2.2.2.2 with h4 | h5 | h6 | h9\n";
 const caseLedger=[];
 for(const d of [4,5,6,9]){
   proof+="    · rcases hDOptions with ha | ha <;>\n        rcases hUOptions with hb | hb <;>\n        rcases hROptions with hc | hc\n";
   for(const a of [0,1])for(const b of [0,1])for(const c of [0,1]){
     const j=I.dur_rows.findIndex(row=>row[0]===d&&row[5]===a&&row[6]===b&&row[7]===c);
     caseLedger.push({d,afterD:a,afterU:b,afterR:c,row:j<0?null:j});
     proof+=j<0?"      · omega\n":"      · exact "+inject(j,I.dur_rows.length,"⟨"+I.dur_fields.map(()=>"by omega").join(",")+"⟩")+"\n";
   }
 }
 proof+="  have hD5Back : d i=5 → backCarry u N (i+1)=1 := by\n"+
 "    intro hFive\n"+
 "    clear hA hRange hQShape hQLower hRQBalance hRQExact hQOptions\n"+
 "    rcases hDURQ with "+I.dur_rows.map((_,i)=>"h"+i).join(" | ")+" <;> omega\n";
 proof+="  have hJoined : "+I.joint_type+" := by\n"+
 "    clear hA hRange hRQBalance hRQExact hQOptions\n"+
 "    rcases hDURQ with "+I.dur_rows.map((_,i)=>"h"+i).join(" | ")+"\n";
 const joinedLedger=[];
 for(let j=0;j<I.dur_rows.length;j++){
   const d=I.dur_rows[j];
   const candidates=I.joint_rows.map((row,k)=>({row,k})).filter(({row})=>row[0]===d[0]&&row[1]===d[1]&&row[2]===d[2]&&row[3]===d[3]&&row[5]===d[4]&&row[8]===d[5]&&row[9]===d[6]&&row[10]===d[7]);
   const small=candidates.find(x=>x.row[4]!==11),eleven=candidates.find(x=>x.row[4]===11);
   if(!small)throw Error("missing small row "+j);
   joinedLedger.push({DUR_row:j,small_row:small.k,eleven_row:eleven?eleven.k:null});
   proof+="    · rcases hQShape with hSmall | hEleven\n";
   proof+="      · exact "+inject(small.k,I.joint_rows.length,"⟨"+I.joint_fields.map(()=>"by omega").join(",")+"⟩")+"\n";
   proof+=eleven?"      · exact "+inject(eleven.k,I.joint_rows.length,"⟨"+I.joint_fields.map(()=>"by omega").join(",")+"⟩")+"\n":"      · omega\n";
 }
 proof+="  exact ⟨hRange,hA,hRQExact,hD5Back,hJoined⟩\n";
 const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 4000000\n";
 const opens="open DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n";
 const helpers=I.helper_names.map(n=>U.decl(I.range.raw,n));
 const source="import P196.Direct196Nongrowth.GrowingOneFreeFutureBacks\nimport P196.Direct196Nongrowth.NongrowingOneOneFutureRange\n\n"+
 "/-! SOURCE_ONLY_UNCOMPILED. SAME current R-to-Q join of the complete free A profiles and D/U/R range. All earlier results and free following ports are retained; no actual196 occurrence is claimed. -/\n"+
 options+opens+"namespace "+I.module+"\n\n"+helpers.join("\n")+"\n"+
 "theorem "+I.endpoint+"\n"+I.header+" :\n    "+I.result_type+" := by\n"+proof+
 "\n#print axioms "+I.module+"."+I.endpoint+"\nend "+I.module+"\n";
 const sig=U.signature(source,I.endpoint);if(sig.names.length!==35)throw Error("full35 actual "+sig.names.length);
 const audit="import "+I.module+"\n\n"+options+opens+"\n"+
 "theorem audit_"+I.endpoint+"\n"+I.header+" :\n    "+I.result_type+" := by\n"+
 "  exact @"+I.module+"."+I.endpoint+" "+sig.names.join(" ")+"\n\n#print axioms "+I.module+"."+I.endpoint+"\n";
 const metadata={schema:"p196-growing-one-DUR-join-source-v1",status:"SOURCE_ONLY_UNCOMPILED",module:I.module,endpoint:I.endpoint,arity:35,top_level_fields:5,joined_rows:13,DURQ_rows:12,fully_expanded_future_families:17,complete_type:sig.source_type,source:H.textPin(source),audit:H.textPin(audit),helpers:helpers.map((raw,k)=>({name:I.helper_names[k],pin:H.textPin(raw),donor:I.range.pin,literal:true})),dependencies:{range:I.range.pin,range_peer:I.range_peer.pin,free:I.free.pin,free_status:I.free_author},source_corrections:0,audit_corrections:0,native:I.native,scope:I.scope};
 const ledger={schema:"p196-growing-one-DUR-join-ledger-v1",arguments:sig.names,complete_type:sig.source_type,DURQ_fields:I.dur_fields,DURQ_rows:I.dur_rows,joined_fields:I.joint_fields,joined_rows:I.joint_rows,bounded_case_construction:caseLedger,joined_case_construction:joinedLedger,parent_result_order:["whole range13","whole freeA21","SAME Q=2R+afterBackR","D5 implies afterBackU1","thirteen joined coefficient/carry profiles"],scope:I.scope};
 return {source,audit,metadata:U.json(metadata),ledger:U.json(ledger),proof};
}