function buildPrecenterSource(I){
const frames=JSON.parse(I.frame_profiles_raw).profiles;
const by=Object.fromEntries(frames.map(f=>[f.name,f]));
const checks=[],ck=(name,ok,detail={})=>{checks.push({name,passed:!!ok,detail});if(!ok)throw Error(name);};
const list=a=>"["+a.join(", ")+"]",ql=(q,n)=>list(Array.from({length:n},(_,i)=>q+" "+i));
const wd=k=>k===0?"L":"L + "+k;
let source="import P196.Foundations.LychrelDigitSums\n\nnamespace P196.Direct196Nongrowth.GroupThreePrecenterFuture\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\nset_option maxRecDepth 4000\nset_option maxHeartbeats 8000000\n\n";
source+=I.helpers_source+"\n"+I.frame_source_raw+"\n";
const endpoints=[];
function body(b){
 let s="";
 const add=x=>{s+=x+"\n";};
 const get=(label,expr,table,index)=>{
  add("  have "+label+" : "+expr+" = "+index.value+" := by");
  add("    have he := congrArg (fun xs : List Nat => xs["+index.at+"]?.getD 0) "+table);
  add("    exact he");
 };
 const adm=(row,tag,width,old,oldTag,oldWidth)=>{
  add("  have hAdm"+tag+" : Admissible ("+wd(width)+") "+row+" := by");
  add("    have he := NormalizationBridge.admissible_next "+old+" ("+wd(oldWidth)+") "+(oldTag==="F"?"hf":"hAdm"+oldTag));
  add("    simpa only [nextWidth, h"+oldTag+"Grow, Nat.one_ne_zero, if_true, if_false, Nat.add_assoc] using he");
 };
 const apply=(name,row,tag,width,pref,bound,next,nextTag)=>{
  const f=by[name];
  add("  obtain ⟨h"+tag+"Grow, h"+tag+"LowTable, h"+tag+"BackTable, h"+nextTag+"Prefix⟩ :=");
  add("    frame_"+name+" "+row+" ("+wd(width)+") hAdm"+tag+" (by omega) "+pref+" "+bound);
  add("  change "+ql(next,f.out.length)+" = "+list(f.out)+" at h"+nextTag+"Prefix");
 };
 const take=(label,row,n,from,expected)=>{
  add("  have "+label+" : "+ql(row,n)+" = "+list(expected)+" := by");
  add("    have he := congrArg (fun xs : List Nat => xs.take "+n+") "+from);
  add("    exact he");
 };
 const low=(tag,row,i)=>{
  const f=by[tag+b];
  get("h"+tag+"Lo"+i,"carry "+row+" "+i,"h"+tag+"LowTable",{at:i,value:f.low[i]});
 };
 for(const [row,old,width] of [["a","f",0],["e","a",1],["d","e",2],["u","d",3],["r","u",3],["q","r",3],["s","q",3]])
  add("  let "+row+" := nextColumns "+old+" ("+wd(width)+")");
 add("  have hFCutBack : backCarry f L cut = 1 := back_high f L cut hf (by omega) (by omega)");
 add("  have hFBackBand : ∀ i, 6 ≤ i → i ≤ cut → backCarry f L i = 1 := by");
 add("    intro i hi hib");
 add("    exact (back_nines f L 6 cut hf (by omega) (by omega) hNine i hi hib).trans hFCutBack");
 add("  have hFBack13 : backCarry f L 13 = 1 := hFBackBand 13 (by omega) (by omega)");
 const lo6=b===6?0:1,initialOut=by[b===6?"F86":"F815"].out;
 add("  have hInitial : carry f L = 1 ∧ carry f 6 = "+lo6+" ∧");
 add("      "+ql("a",13)+" = "+list(initialOut)+" := by");
 add("    rcases h4 with h4 | h4");
 for(const a of [8,17]){
  const name="F"+a+b,T=by[name];
  add("    · have hp : "+ql("f",13)+" = "+list(T.q)+" := by");
  add("        simp only [h0, h1, h2, h3, h4, h5,");
  add("          "+Array.from({length:7},(_,j)=>"hNine "+(j+6)+" (by omega) (by omega)").join(", ")+"]");
  add("      obtain ⟨hg, hl, hb, hn⟩ := frame_"+name+" f L hf (by omega) hp hFBack13");
  add("      have hl6 : carry f 6 = "+lo6+" := by");
  add("        have he := congrArg (fun xs : List Nat => xs[6]?.getD 0) hl");
  add("        exact he");
  add("      exact ⟨hg, hl6, hn⟩");
 }
 add("  obtain ⟨hFGrow, hFLo6, hAPrefix⟩ := hInitial");
 adm("a","A",1,"f","F",0);
 if(b===6){
 add("  have hFLowBand : ∀ i, 6 ≤ i → i ≤ cut → carry f i = 0 := by");
 add("    intro i hi hib");
 add("    exact (low_nines f L 6 cut hf (by omega) (by omega) hNine i hi hib).trans hFLo6");
 add("  have hANine : ∀ i, 7 ≤ i → i < cut → a i = 9 := by");
 add("    intro i hi hic");
 add("    have he := growing_balance f L i hf (by omega) (by omega) hFGrow");
 add("    have hqi := hNine i (by omega) hic");
 add("    have hqp := hNine (i - 1) (by omega) (by omega)");
 add("    have hli := hFLowBand i (by omega) (by omega)");
 add("    have hln := hFLowBand (i + 1) (by omega) (by omega)");
 add("    have hbi := hFBackBand i (by omega) (by omega)");
 add("    have hbp := hFBackBand (i - 1) (by omega) (by omega)");
 add("    change nextColumns f L i = 9");
 add("    omega");
 add("  have hARange : 5 ≤ a cut ∧ a cut ≤ 8 := by");
 add("    have he := growing_balance f L cut hf (by omega) (by omega) hFGrow");
 add("    have hqp := hNine (cut - 1) (by omega) (by omega)");
 add("    have hli := hFLowBand cut (by omega) (by omega)");
 add("    have hln := low_high f L cut hf (by omega) (by omega)");
 add("    have hbp := hFBackBand (cut - 1) (by omega) (by omega)");
 add("    have hBound := hf.2.2.1 cut (by omega)");
 add("    change 5 ≤ nextColumns f L cut ∧ nextColumns f L cut ≤ 8");
 add("    omega");
 add("  have hACutBack : backCarry a (L + 1) cut = 0 := back_small a (L + 1) cut hAdmA (by omega) hARange.2");
 add("  have hABackBand : ∀ i, 7 ≤ i → i ≤ cut → backCarry a (L + 1) i = 0 := by");
 add("    intro i hi hib");
 add("    exact (back_nines a (L + 1) 7 cut hAdmA (by omega) (by omega) hANine i hi hib).trans hACutBack");
 add("  have hABack13 := hABackBand 13 (by omega) (by omega)");
 apply("A6","a","A",1,"hAPrefix","hABack13","e","E");
 adm("e","E",2,"a","A",1);low("A","a",7);
 add("  have hALowBand : ∀ i, 7 ≤ i → i ≤ cut → carry a i = 1 := by");
 add("    intro i hi hib");
 add("    exact (low_nines a (L + 1) 7 cut hAdmA (by omega) (by omega) hANine i hi hib).trans hALo7");
 add("  have hENine : ∀ i, 8 ≤ i → i < cut → e i = 9 := by");
 add("    intro i hi hic");
 add("    have he := growing_balance a (L + 1) i hAdmA (by omega) (by omega) hAGrow");
 add("    have hqi := hANine i (by omega) hic");
 add("    have hqp := hANine (i - 1) (by omega) (by omega)");
 add("    have hli := hALowBand i (by omega) (by omega)");
 add("    have hln := hALowBand (i + 1) (by omega) (by omega)");
 add("    have hbi := hABackBand i (by omega) (by omega)");
 add("    have hbp := hABackBand (i - 1) (by omega) (by omega)");
 add("    change nextColumns a (L + 1) i = 9");
 add("    omega");
 add("  have hERange : 15 ≤ e cut ∧ e cut ≤ 18 := by");
 add("    have he := growing_balance a (L + 1) cut hAdmA (by omega) (by omega) hAGrow");
 add("    have hqp := hANine (cut - 1) (by omega) (by omega)");
 add("    have hli := hALowBand cut (by omega) (by omega)");
 add("    have hln := low_small a (L + 1) cut hAdmA (by omega) hARange.2");
 add("    have hbp := hABackBand (cut - 1) (by omega) (by omega)");
 add("    change 15 ≤ nextColumns a (L + 1) cut ∧ nextColumns a (L + 1) cut ≤ 18");
 add("    change 5 ≤ a cut ∧ a cut ≤ 8 at hARange");
 add("    omega");
 add("  have hECutBack : backCarry e (L + 2) cut = 1 := back_high e (L + 2) cut hAdmE (by omega) (by omega)");
 add("  have hEBackBand : ∀ i, 8 ≤ i → i ≤ cut → backCarry e (L + 2) i = 1 := by");
 add("    intro i hi hib");
 add("    exact (back_nines e (L + 2) 8 cut hAdmE (by omega) (by omega) hENine i hi hib).trans hECutBack");
 add("  have hEBack13 := hEBackBand 13 (by omega) (by omega)");
 apply("E6","e","E",2,"hEPrefix","hEBack13","d","D");
 adm("d","D",3,"e","E",2);low("E","e",8);
 add("  have hELowBand : ∀ i, 8 ≤ i → i ≤ cut → carry e i = 0 := by");
 add("    intro i hi hib");
 add("    exact (low_nines e (L + 2) 8 cut hAdmE (by omega) (by omega) hENine i hi hib).trans hELo8");
 add("  have hDNine : ∀ i, 9 ≤ i → i < cut → d i = 9 := by");
 add("    intro i hi hic");
 add("    have he := growing_balance e (L + 2) i hAdmE (by omega) (by omega) hEGrow");
 add("    have hqi := hENine i (by omega) hic");
 add("    have hqp := hENine (i - 1) (by omega) (by omega)");
 add("    have hli := hELowBand i (by omega) (by omega)");
 add("    have hln := hELowBand (i + 1) (by omega) (by omega)");
 add("    have hbi := hEBackBand i (by omega) (by omega)");
 add("    have hbp := hEBackBand (i - 1) (by omega) (by omega)");
 add("    change nextColumns e (L + 2) i = 9");
 add("    omega");
 add("  have hDRange : 5 ≤ d cut ∧ d cut ≤ 8 := by");
 add("    have he := growing_balance e (L + 2) cut hAdmE (by omega) (by omega) hEGrow");
 add("    have hqp := hENine (cut - 1) (by omega) (by omega)");
 add("    have hli := hELowBand cut (by omega) (by omega)");
 add("    have hln := low_high e (L + 2) cut hAdmE (by omega) (by omega)");
 add("    have hbp := hEBackBand (cut - 1) (by omega) (by omega)");
 add("    change 5 ≤ nextColumns e (L + 2) cut ∧ nextColumns e (L + 2) cut ≤ 8");
 add("    omega");
 add("  have hDCutBack : backCarry d (L + 3) cut = 0 := back_small d (L + 3) cut hAdmD (by omega) hDRange.2");
 add("  have hDBackBand : ∀ i, 9 ≤ i → i ≤ cut → backCarry d (L + 3) i = 0 := by");
 add("    intro i hi hib");
 add("    exact (back_nines d (L + 3) 9 cut hAdmD (by omega) (by omega) hDNine i hi hib).trans hDCutBack");
 add("  have hDBack13 := hDBackBand 13 (by omega) (by omega)");
 apply("D6","d","D",3,"hDPrefix","hDBack13","u","U");
 adm("u","U",3,"d","D",3);low("D","d",9);
 add("  have hDLowBand : ∀ i, 9 ≤ i → i ≤ cut → carry d i = 1 := by");
 add("    intro i hi hib");
 add("    exact (low_nines d (L + 3) 9 cut hAdmD (by omega) (by omega) hDNine i hi hib).trans hDLo9");
 add("  have hUNine : ∀ i, 9 ≤ i → i < cut → u i = 9 := by");
 add("    intro i hi hic");
 add("    have he := nongrowing_balance d (L + 3) i hAdmD (by omega) hDGrow");
 add("    have hqi := hDNine i (by omega) hic");
 add("    have hli := hDLowBand i (by omega) (by omega)");
 add("    have hln := hDLowBand (i + 1) (by omega) (by omega)");
 add("    have hbi := hDBackBand i (by omega) (by omega)");
 add("    have hbn := hDBackBand (i + 1) (by omega) (by omega)");
 add("    change nextColumns d (L + 3) i = 9");
 add("    omega");
 add("  have hURange : 11 ≤ u cut ∧ u cut ≤ 18 := by");
 add("    have he := nongrowing_balance d (L + 3) cut hAdmD (by omega) hDGrow");
 add("    have hli := hDLowBand cut (by omega) (by omega)");
 add("    have hln := low_small d (L + 3) cut hAdmD (by omega) hDRange.2");
 add("    have hbn := back_bit d (L + 3) (cut + 1) hAdmD");
 add("    change 11 ≤ nextColumns d (L + 3) cut ∧ nextColumns d (L + 3) cut ≤ 18");
 add("    omega");
 add("  have hUCutBack : backCarry u (L + 3) cut = 1 := back_high u (L + 3) cut hAdmU (by omega) (by omega)");
 add("  have hUBackBand : ∀ i, 9 ≤ i → i ≤ cut → backCarry u (L + 3) i = 1 := by");
 add("    intro i hi hib");
 add("    exact (back_nines u (L + 3) 9 cut hAdmU (by omega) (by omega) hUNine i hi hib).trans hUCutBack");
 add("  have hUBack13 := hUBackBand 13 (by omega) (by omega)");
 apply("U6","u","U",3,"hUPrefix","hUBack13","r","R");
 adm("r","R",3,"u","U",3);
 get("hR12","r 12","hRPrefix",{at:12,value:0});
 add("  have hRBack12 : backCarry r (L + 3) 12 = 0 := back_small r (L + 3) 12 hAdmR (by omega) (by omega)");
 take("hRPrefix12","r",12,"hRPrefix",by.R6.q);
 apply("R6","r","R",3,"hRPrefix12","hRBack12","q","Q");
 adm("q","Q",3,"r","R",3);
 get("hQ11","q 11","hQPrefix",{at:11,value:0});
 add("  have hQBack11 : backCarry q (L + 3) 11 = 0 := back_small q (L + 3) 11 hAdmQ (by omega) (by omega)");
 apply("Q6","q","Q",3,"hQPrefix","hQBack11","s","S");
 }else{
 for(const [name,row,tag,width,bidx,next,nextTag,nextWidth] of [
  ["A15","a","A",1,12,"e","E",2],
  ["E15","e","E",2,12,"d","D",3],
  ["D15","d","D",3,12,"u","U",3],
  ["U15","u","U",3,11,"r","R",3],
  ["R15","r","R",3,10,"q","Q",3],
  ["Q15","q","Q",3,9,"s","S",4]
 ]){
  const small=name==="Q15"?2:0;
  get("h"+tag+"Small",row+" "+bidx,"h"+tag+"Prefix",{at:bidx,value:small});
  add("  have h"+tag+"Boundary : backCarry "+row+" ("+wd(width)+") "+bidx+" = 0 :=");
  add("    back_small "+row+" ("+wd(width)+") "+bidx+" hAdm"+tag+" (by omega) (by omega)");
  const available=name==="A15"||name==="E15"?13:name==="D15"?13:name==="U15"?12:name==="R15"?11:10;
  const n=by[name].q.length;
  let pref="h"+tag+"Prefix";
  if(n<available){pref+="Short";take(pref,row,n,"h"+tag+"Prefix",by[name].q);}
  apply(name,row,tag,width,pref,"h"+tag+"Boundary",next,nextTag);
  if(nextTag!=="S")adm(next,nextTag,nextWidth,row,tag,width);
 }
 }
 const target=b===6?6:8,value=b===6?13:8;
 get("hSValue","s "+target,"hSPrefix",{at:target,value});
 const wrows=[["f","F",0,1],["a","A",1,2],["e","E",2,3],["d","D",3,3],["u","U",3,3],["r","R",3,3],["q","Q",3,4]];
 for(const [row,tag,w,nw]of wrows){
  add("  have hw"+tag+" : nextWidth "+row+" ("+wd(w)+") = "+wd(nw)+" := by");
  add("    simp only [nextWidth, h"+tag+"Grow, Nat.one_ne_zero, if_true, if_false] <;> omega");
 }
 add("  have hSame : iterPairs f L 7 = (L + 4, s) := by");
 add("    simp only [iterPairs, hwF, hwA, hwE, hwD, hwU, hwR, hwQ]");
 add("  refine ⟨?_, ?_⟩");
 add("  · exact congrArg (fun st : Nat × (Nat → Nat) => st.1) hSame");
 add("  · exact (congrArg (fun st : Nat × (Nat → Nat) => st.2 "+target+") hSame).trans hSValue");
 return s;
}
for(const b of [6,15]){
 const name=b===6?"precenter_six_large_exit":"precenter_fifteen_high_exit";
 const min=b===6?15:10,target=b===6?6:8,value=b===6?13:8;
 source+="theorem "+name+" (f : Nat → Nat) (L cut : Nat)\n";
 source+="    (hf : Admissible L f) (hCut : 13 ≤ cut) (hRoom : 2 * cut < L)\n";
 source+="    (h0 : f 0 = 18) (h1 : f 1 = 16) (h2 : f 2 = 13)\n";
 source+="    (h3 : f 3 = 5) (h4 : f 4 = 8 ∨ f 4 = 17) (h5 : f 5 = "+b+")\n";
 source+="    (hNine : ∀ i, 6 ≤ i → i < cut → f i = 9) (hExit : "+min+" ≤ f cut) :\n";
 source+="    (iterPairs f L 7).1 = L + 4 ∧ (iterPairs f L 7).2 "+target+" = "+value+" := by\n";
 source+=body(b)+"\n";
 endpoints.push(name);
}
source+="end P196.Direct196Nongrowth.GroupThreePrecenterFuture\n";
ck("Foundation only",source.startsWith("import P196.Foundations.LychrelDigitSums\n")&&source.split("\n").filter(l=>l.startsWith("import ")).length===1);
ck("two public endpoints",source.split("\n").filter(l=>l.startsWith("theorem ")).length===2);
const endpointData=endpoints.map(name=>{const sig=U.signature(source,name);ck(name+" fourteen arguments",sig.names.length===14,{names:sig.names});return{name,fully_qualified_name:"P196.Direct196Nongrowth.GroupThreePrecenterFuture."+name,arguments:sig.names.length,argument_names:sig.names,full_type:"∀ "+sig.binderText.trim()+",\n    "+sig.returnType.trim()};});
let audit="import P196.Direct196Nongrowth.GroupThreePrecenterFuture\nopen DecimalDigits FoldedDecimal DecimalZeroGap OverflowCarryNormalization\n\n";
for(const e of endpointData)audit+="example : "+e.full_type+" := @"+e.fully_qualified_name+"\n\n#print axioms "+e.fully_qualified_name+"\n\n";
ck("no assumed center equality",!source.includes("hCenter :")&&!source.includes("N = 2 *"));
ck("no unproved Lean placeholders",!/\bsorry\b|\badmit\b|\baxiom\s|\bnative_decide\b/.test(source));
ck("no uniform-center module import",!source.includes("import P196.Direct196Nongrowth.GroupThreeCenteredFutureProfile"));
ck("F6 four cut barriers",["hARange : 5","hERange : 15","hDRange : 5","hURange : 11"].every(x=>source.includes(x)));
ck("both F4 cases retained",source.includes("frame_F86")&&source.includes("frame_F176")&&source.includes("frame_F815")&&source.includes("frame_F1715"));
return{source,audit,metadata:U.json({schema:"p196-precenter-endpoints-v1",module:"P196.Direct196Nongrowth.GroupThreePrecenterFuture",full_endpoints:2,endpoints:endpointData,source:H.textPin(source),audit:H.textPin(audit),source_path:"GroupThreePrecenterFuture.lean.txt",audit_path:"ImportedAudit.lean.txt",status:"SOURCE_ONLY; PEER_AND_NATIVE_PENDING",imports:["P196.Foundations.LychrelDigitSums"]}),
report:U.json({schema:"p196-precenter-source-author-report-v1",passed:checks.every(x=>x.passed),checks,finite_transfer_checks:JSON.parse(I.frame_report_raw).checks.length,scope:"Uniform actual carry/interval deductions, arbitrary remaining interior. Exact same seven iterPairs steps; no numeric-width sampling, graph, census, actual196 or first-hit conclusion.",source:H.textPin(source),audit:H.textPin(audit),native:false})};
}
