function buildFresh18Through58(result) {
  "use strict";
  const ck=(v,m)=>{if(!v)throw Error(m);};
  ck(result.schema==="p196-fresh18-phase53-through69-result-v1" &&
    result.status==="COMPLETE" && result.counts.physical_nodes===230 &&
    result.counts.bit_obligations_completed===460 &&
    result.counts.dead_roots===18 && result.counts.surviving_roots===0,"EXACT_COMPLETED_RESULT_REQUIRED");
  const ns="W20ScalarT240.Terminal22Selected16Fresh18Through58";
  const module="P196.W20ScalarT240.Terminal22Selected16Fresh18Through58";
  const row=q=>"["+q.join(",")+"]";
  const rows=qs=>"["+qs.map(row).join(",")+"]";
  const cmp=(a,b)=>{for(let i=0;i<Math.min(a.length,b.length);i++)if(a[i]!==b[i])return a[i]-b[i];return a.length-b.length;};
  const tree=qs=>{if(!qs.length)return ".empty";const m=Math.floor(qs.length/2);return "(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";};
  const header=imports=>imports.map(x=>"import "+x).join("\n")+"\n\nnamespace "+ns+"\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest JointChargeSupport\nset_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n\n";
  const finish=(text,prints)=>text+"\n"+prints.map(x=>"#print axioms "+x).join("\n")+"\nend "+ns+"\n";
  const files=[],layers={};
  for(let s=53;s<=58;s++){
    layers[s]=result.nodes.filter(n=>n.phase===s).map(n=>n.prefix.slice()).sort(cmp);
    ck(layers[s].length===result.layers.find(l=>l.phase===s).node_ids.length,"LAYER_COUNT");
    const keys=layers[s].map(q=>q.join(","));
    ck(new Set(keys).size===keys.length &&
      layers[s].every(q=>q.length===13-Math.floor((s-21)/4)&&q.every(x=>Number.isInteger(x)&&x>=0&&x<19)),"LAYER_ROWS");
  }
  ck(JSON.stringify(Object.values(layers).map(x=>x.length))==="[18,36,38,75,63,0]","EXACT_LAYERS");
  ck(result.nodes.every(n=>n.phase<=57)&&result.root_summaries.every(r=>r.last_reachable_phase===57),"EMPTY58_COMPLETE");
  let data=header(["P196.W20ScalarT240.Terminal22Selected16CodeOneThirdLateThrough69Guards"]);
  data+="abbrev guard := LatePrefixTransport.headGuard\n\n";
  const dataPrints=[];
  for(let s=53;s<=58;s++){
    data+="def fullAt"+s+" : List (List Nat) := "+rows(layers[s])+"\n\n";
    data+="def fullTree"+s+" : PrefixTree :=\n  "+tree(layers[s])+"\n\n";
    data+="def fullForest"+s+" : Forest := .leaf fullTree"+s+"\n\n";
    data+="theorem full_members"+s+" : forestMembers fullForest"+s+"=fullAt"+s+" := by\n  rfl\n\n";
    dataPrints.push("full_members"+s);
  }
  data+="theorem full_empty58 : fullAt58=[] := rfl\n";
  dataPrints.push("full_empty58");
  files.push({module:module+"Data",text:finish(data,dataPrints),kind:"saved-literal-data"});
  let partCount=0;
  for(let s=53;s<58;s++){
    let text=header([module+"Data"]),names=[],proofNames=[],prints=[];
    for(let j=0;j<layers[s].length;j+=16){
      const suffix=String(j/16).padStart(3,"0"),name="fullPart"+s+"_"+suffix,proof="fullPartStep"+s+"_"+suffix;
      names.push(name);proofNames.push(proof);partCount++;
      text+="def "+name+" : List (List Nat) := "+rows(layers[s].slice(j,j+16))+"\n\n";
      text+="theorem "+proof+" :\n    forestStepClaim "+s+" "+name+" fullForest"+(s+1)+" (guard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide +kernel\n\n";
      prints.push(proof);
    }
    const concat=i=>i===names.length-1?names[i]:"("+names[i]+" ++ "+concat(i+1)+")";
    const compose=i=>i===names.length-1?proofNames[i]:
      "(PrefixTreeForest.append_sources "+s+" "+names[i]+" "+concat(i+1)+" fullForest"+(s+1)+" (guard "+(s+1)+") "+proofNames[i]+" "+compose(i+1)+")";
    text+="theorem fullStep"+s+" :\n    forestStepClaim "+s+" fullAt"+s+" fullForest"+(s+1)+" (guard "+(s+1)+") := by\n";
    text+="  change forestStepClaim "+s+" "+concat(0)+" fullForest"+(s+1)+" (guard "+(s+1)+")\n  exact "+compose(0)+"\n";
    prints.push("fullStep"+s);
    files.push({module:module+"Finite"+s,text:finish(text,prints),kind:"both-inlet-finite-certificate"});
  }
  files.push({module:module+"Finite",text:Array.from({length:5},(_,i)=>"import "+module+"Finite"+(53+i)).join("\n")+"\n",kind:"import-aggregate"});
  let actual=header([module+"Finite"]);
  actual+="/-- All eighteen literal phase53 entries contradict the SAME actual row family by58. The supplied width5 includes the boundary case. -/\n";
  actual+="theorem caps_phase53_excluded\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw5 : 5≤width)\n    (hentry : (rows.getD (b+53) []).take 5∈fullAt53) : False := by\n";
  for(let s=53;s<58;s++){
    const k=13-Math.floor((s-21)/4),kn=13-Math.floor((s+1-21)/4),input=s===53?"hentry":"h"+s;
    actual+="  have h"+(s+1)+" : (rows.getD (b+"+(s+1)+") []).take "+kn+"∈fullAt"+(s+1)+" := by\n";
    actual+="    simpa only [full_members"+(s+1)+"] using\n      (LatePrefixTransport.caps_late_guarded_forward_mem width rows hc b hb\n";
    actual+="        "+s+" (by decide) (by decide) "+k+" (by decide) (by omega)\n";
    actual+="        fullAt"+s+" (forestMembers fullForest"+(s+1)+") (guard "+(s+1)+") "+input+"\n";
    actual+="        (by simpa only [guard] using\n          (LatePrefixTransport.caps_late_head_guard width rows hc b hb\n            "+(s+1)+" (by decide) (by decide) "+kn+" (by decide)))\n";
    actual+="        (Terminal22Selected16CodeOneThirdLateThrough69.forest_step_members\n          "+s+" fullAt"+s+" fullForest"+(s+1)+" (guard "+(s+1)+") fullStep"+s+"))\n";
  }
  actual+="  simpa only [full_empty58,List.not_mem_nil] using h58\n";
  files.push({module:module+"Actual",text:finish(actual,["caps_phase53_excluded"]),kind:"same-row-actual-exclusion"});
  let context=header([module+"Actual","P196.W20ScalarT240.Terminal22Selected16Fresh43Through53Context"]);
  context+="theorem phase53_rows_eq_residual :\n    fullAt53=Terminal22Selected16Fresh43Through53.residual53 := by decide\n\n";
  context+="theorem caps_residual53_excluded\n    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw5 : 5≤width)\n    (hentry : (rows.getD (b+53) []).take 5∈Terminal22Selected16Fresh43Through53.residual53) : False := by\n  apply caps_phase53_excluded width rows hc b hb hw5\n  simpa only [phase53_rows_eq_residual] using hentry\n\n";
  const common="    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n";
  context+="theorem caps_unmatched45_excluded\n"+common+
    "    (hentry : (rows.getD (b+45) []).take 7∈Terminal22Selected16FreshPhase45Partition.unmatched45) : False := by\n"+
    "  have h53 := (Terminal22Selected16Fresh43Through53.caps_unmatched45_cover18\n    width rows hc b hb hw15 h27 h36 hentry).2\n"+
    "  exact caps_residual53_excluded width rows hc b hb (by omega) h53\n\n";
  context+="theorem caps_fresh45_excluded\n"+common+
    "    (hentry : (rows.getD (b+45) []).take 7∈Terminal22Selected16FreshResidual36Through45.rows45) : False := by\n"+
    "  have h45 := Terminal22Selected16FreshPhase45Partition.caps_phase45_unmatched\n    width rows hc b hb hw15 h27 h36 hentry\n"+
    "  exact caps_unmatched45_excluded width rows hc b hb hw15 h27 h36 h45\n\n";
  context+="theorem caps_fresh36_excluded\n"+common+
    "    (hentry : (rows.getD (b+36) []).take 10∈Terminal22Selected16FreshResidual36Through45.seedRows) : False := by\n"+
    "  have h45 := Terminal22Selected16FreshResidual36Through45.caps_entry36_endpoint45\n    width rows hc b hb hw15 h27 h36 hentry\n"+
    "  exact caps_fresh45_excluded width rows hc b hb hw15 h27 h36 h45\n\n";
  context+="/-- Preserve the original Fin8 packed carry, code.val/2=1 and residual24 entry. This does not exclude other codes or remove h27/h36. -/\n";
  context+="theorem caps_residual24_excluded\n"+common+
    "    (code : Fin 8)\n    (hcode : code.val=highCarry (b+22) (rows.getD (b+22) []) 12+\n      2*highCarry (b+23) (rows.getD (b+23) []) 12+\n      4*highCarry (b+24) (rows.getD (b+24) []) 12)\n"+
    "    (hremaining : code.val/2=1)\n"+
    "    (hsrc : (rows.getD (b+24) []).take 15∈Terminal22Selected16FreshPhase23Code1Residual.residual24Rows) : False := by\n"+
    "  have h53 := (Terminal22Selected16Fresh43Through53.caps_residual24_cover18\n    width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc).2\n"+
    "  exact caps_residual53_excluded width rows hc b hb (by omega) h53\n";
  const contextPrints=["phase53_rows_eq_residual","caps_residual53_excluded","caps_unmatched45_excluded","caps_fresh45_excluded","caps_fresh36_excluded","caps_residual24_excluded"];
  files.push({module:module+"Context",text:finish(context,contextPrints),kind:"original-context-composition"});
  for(const f of files){
    f.path="source/"+f.module.replaceAll(".","/")+".lean.txt";
    f.imports=[...f.text.matchAll(/^import (.+)$/gm)].map(m=>m[1]);
    f.prints=[...f.text.matchAll(/^#print axioms (.+)$/gm)].map(m=>ns+"."+m[1]);
    ck(!/\b(sorry|admit|axiom|native_decide|unsafe)\b/.test(f.text.replace(/^#print axioms.*$/gm,"")),"FORBIDDEN_PROOF_TOKEN");
  }
  return {schema:"p196-fresh18-through58-generated-source-v1",status:"SOURCE_ONLY_NATIVE_PENDING",
    files,counts:{sources:files.length,finite_parts:partCount,prints:files.reduce((n,f)=>n+f.prints.length,0)},
    layers:Object.entries(layers).map(([phase,rs])=>({phase:Number(phase),rows:rs.length})),
    qualification:"No physical or guard predicate is evaluated by this generator. Complete finite Lean claims retain both Fin2 inlets. Kernel compilation and independent whole-source review remain required."};
}
