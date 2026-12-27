function generateFresh43Lean(saved,lookup,oldActual){
"use strict";
if(saved.status!=="COMPLETE"||saved.counts.physical_nodes!==1156||lookup.missing.length!==18)throw Error("EXACT_SAVED_INPUTS");
const ns="Terminal22Selected16Fresh43Through53",oldns="Terminal22Selected16CodeOneThirdResidualThrough53",files=[];
const metadata={schema:"p196-fresh43-lean-generation-v1",status:"SOURCE_ONLY_NOT_NATIVE",predicate_evaluations:0,phases:[],finite_parts:0};
const row=q=>"["+q.join(",")+"]",rows=qs=>"["+qs.map(row).join(",")+"]";
const sorted=qs=>qs.slice().sort((a,b)=>{for(let i=0;i<a.length;i++)if(a[i]!==b[i])return a[i]-b[i];return 0;});
function tree(qs){if(!qs.length)return".empty";const m=Math.floor(qs.length/2);return"(.node "+tree(qs.slice(0,m))+" "+row(qs[m])+" "+tree(qs.slice(m+1))+")";}
const options="set_option autoImplicit false\nset_option Elab.async false\nset_option maxHeartbeats 8000000\nset_option maxRecDepth 100000\n";
const header=(imports,extra="")=>imports.map(x=>"import P196.W20ScalarT240."+x).join("\n")+"\n\nnamespace W20ScalarT240."+ns+"\nopen ExceptionalPrefix PrefixTreeMembership PrefixTreeForest"+extra+"\n"+options+"\n";
function put(suffix,text){files.push({module:"P196.W20ScalarT240."+ns+suffix,path:"P196/W20ScalarT240/"+ns+suffix+".lean",text});}
const deadRoots=new Set(saved.root_summaries.filter(x=>x.status==="DEAD_BY53").map(x=>x.root)),byPhase={};
for(const layer of saved.layers){const nodes=layer.node_ids.map(id=>saved.nodes[id]),full=sorted(nodes.map(n=>n.prefix)),dead=sorted(nodes.filter(n=>n.context_ids.some(id=>deadRoots.has(saved.context_table[id].root))).map(n=>n.prefix));if(new Set(full.map(row)).size!==full.length||new Set(dead.map(row)).size!==dead.length)throw Error("DUPLICATE_ROW");byPhase[layer.phase]={full,dead};}
if(byPhase[53].dead.length)throw Error("DEAD_TERMINAL_NONEMPTY");
let data=header([oldns+"Guards","PrefixTreeForest"]),parts={};
data+="/-- Literal projection of one saved computation; generation evaluates no physical predicates. -/\nabbrev guard := "+oldns+".guard\n\n";
for(let s=45;s<=53;s++){const p=byPhase[s];metadata.phases.push({phase:s,full:p.full.length,dead:p.dead.length});
for(const kind of["full","dead"]){const qs=p[kind];
data+="def "+kind+"At"+s+" : List (List Nat) := "+rows(qs)+"\n\ndef "+kind+"Tree"+s+" : PrefixTree :=\n  "+tree(qs)+"\n\ndef "+kind+"Forest"+s+" : Forest := .leaf "+kind+"Tree"+s+"\n\ntheorem "+kind+"_members"+s+" : forestMembers "+kind+"Forest"+s+"="+kind+"At"+s+" := by\n  rfl\n\n";
if(s<53){const chunks=[];for(let i=0;i<qs.length;i+=16)chunks.push(qs.slice(i,i+16));if(!chunks.length)chunks.push([]);parts[kind+s]=chunks;for(let j=0;j<chunks.length;j++)data+="def "+kind+"Part"+s+"_"+j+" : List (List Nat) := "+rows(chunks[j])+"\n";data+="\n";}
}}
data+="def initial45 : List (List Nat) := "+rows(saved.root_summaries.map(x=>x.prefix))+"\n\ndef live45 : List (List Nat) := "+rows(sorted(saved.root_summaries.filter(x=>x.status==="SURVIVES_THROUGH53").map(x=>x.prefix)))+"\n\n";
data+="theorem initial_full_cover : initial45.all (fun q => decide (q∈fullAt45))=true := by decide\n\ntheorem initial_partition : initial45.all (fun q => decide (q∈deadAt45 ∨ q∈live45))=true := by decide\n\ntheorem dead_empty53 : deadAt53=[] := rfl\n\ntheorem saved_counts : initial45.length=43 ∧ deadAt45.length=36 ∧ live45.length=7 ∧ fullAt53.length=44 := by decide\n\n";
for(let s=45;s<=53;s++)for(const kind of["full","dead"])data+="#print axioms "+kind+"_members"+s+"\n";
data+="#print axioms initial_full_cover\n#print axioms initial_partition\n#print axioms dead_empty53\n#print axioms saved_counts\nend W20ScalarT240."+ns+"\n";put("Data",data);
for(let s=45;s<=52;s++){let t=header([ns+"Data"]),names=[];
for(const kind of["full","dead"]){const chunks=parts[kind+s];metadata.finite_parts+=chunks.length;
for(let j=0;j<chunks.length;j++){const name=kind+"Step"+s+"_part"+j;names.push(name);t+="theorem "+name+" :\n    forestStepClaim "+s+" "+kind+"Part"+s+"_"+j+" "+kind+"Forest"+(s+1)+" (guard "+(s+1)+") := by\n  unfold forestStepClaim\n  decide\n\n";}
const expr=chunks.map((_,j)=>kind+"Part"+s+"_"+j).join(" ++ ");let proof=kind+"Step"+s+"_part"+(chunks.length-1);
for(let j=chunks.length-2;j>=0;j--)proof="(append_sources "+s+" _ _ "+kind+"Forest"+(s+1)+" (guard "+(s+1)+") "+kind+"Step"+s+"_part"+j+" "+proof+")";
t+="theorem "+kind+"Step"+s+" :\n    forestStepClaim "+s+" "+kind+"At"+s+" "+kind+"Forest"+(s+1)+" (guard "+(s+1)+") := by\n  change forestStepClaim "+s+" ("+expr+") "+kind+"Forest"+(s+1)+" (guard "+(s+1)+")\n  exact "+proof+"\n\n";names.push(kind+"Step"+s);}
for(const n of names)t+="#print axioms "+n+"\n";t+="end W20ScalarT240."+ns+"\n";put("Finite"+s,t);}
put("Finite",Array.from({length:8},(_,i)=>"import P196.W20ScalarT240."+ns+"Finite"+(45+i)).join("\n")+"\n");
let actual=oldActual.split(oldns).join(ns).replaceAll("have hg := caps_guards46_to53","have hg := "+oldns+".caps_guards46_to53").replace("forty-nine","thirty-six").replace("set_option maxRecDepth 10000","set_option maxRecDepth 100000");put("Actual",actual);

let c=header([ns+"Actual","Terminal22Selected16FreshPhase45PartitionContext"]," JointChargeSupport");
const matched=sorted(lookup.matched.map(x=>x.prefix)),missing=sorted(lookup.missing.map(x=>x.prefix));
c+="def matched53 : List (List Nat) := "+rows(matched)+"\n\ndef residual53 : List (List Nat) := "+rows(missing)+"\n\n";
c+="theorem initial45_eq_unmatched : initial45=Terminal22Selected16FreshPhase45Partition.unmatched45 := by decide\n\n";
c+="theorem endpoint_partition : fullAt53.all (fun q => decide (q∈matched53 ∨ q∈residual53))=true := by decide\n\n";
c+="theorem matched53_provider : matched53.all (fun q => decide (q∈"+oldns+".fullAt53))=true := by decide\n\n";
c+="theorem endpoint_counts : matched53.length=26 ∧ residual53.length=18 := by decide\n\n";
const params="    (width : Nat) (rows : List (List Nat)) (hc : capsB width rows=true)\n    (b : Nat) (hb : b=0 ∨ b=80 ∨ b=160) (hw15 : 15≤width)\n    (h27 : (rows.getD (b+27) []).take 7=[14,13,6,4,6,5,2])\n    (h36 : (rows.getD (b+36) []).getD 4 0=13)\n";
c+="/-- An arbitrary actual entry in the43 unmatched rows has one of18 remaining endpoints. No old code1 assumption is inferred. -/\n";
c+="theorem caps_unmatched45_cover18\n"+params+
"    (hentry : (rows.getD (b+45) []).take 7∈Terminal22Selected16FreshPhase45Partition.unmatched45) :\n"+
"    (rows.getD (b+45) []).take 7∈live45 ∧ (rows.getD (b+53) []).take 5∈residual53 := by\n"+
"  have hi : (rows.getD (b+45) []).take 7∈initial45 := by\n    simpa only [initial45_eq_unmatched] using hentry\n"+
"  have h := caps_initial45_cover width rows hc b hb hw15 h27 h36 hi\n"+
"  have hp := of_decide_eq_true (List.all_eq_true.mp endpoint_partition _ h.2)\n"+
"  refine ⟨h.1,?_⟩\n  rcases hp with hm | hr\n"+
"  · have hold := of_decide_eq_true (List.all_eq_true.mp matched53_provider _ hm)\n"+
"    exact False.elim (Terminal22Selected16CodeOneThirdClosed.caps_full53_excluded\n"+
"      width rows hc b hb (by omega) hold)\n  · exact hr\n\n";
c+="/-- Preserve the actual Fin8 carry code, code.val/2=1 and residual24 entry through the complete new finite cover. -/\n";
c+="theorem caps_residual24_cover18\n"+params+
"    (code : Fin 8)\n"+
"    (hcode : code.val=highCarry (b+22) (rows.getD (b+22) []) 12+\n"+
"      2*highCarry (b+23) (rows.getD (b+23) []) 12+\n"+
"      4*highCarry (b+24) (rows.getD (b+24) []) 12)\n"+
"    (hremaining : code.val/2=1)\n"+
"    (hsrc : (rows.getD (b+24) []).take 15∈Terminal22Selected16FreshPhase23Code1Residual.residual24Rows) :\n"+
"    (rows.getD (b+45) []).take 7∈live45 ∧ (rows.getD (b+53) []).take 5∈residual53 := by\n"+
"  have h45 := Terminal22Selected16FreshPhase45Partition.caps_residual24_unmatched45\n"+
"    width rows hc b hb hw15 h27 h36 code hcode hremaining hsrc\n"+
"  exact caps_unmatched45_cover18 width rows hc b hb hw15 h27 h36 h45\n\n";
for(const n of["initial45_eq_unmatched","endpoint_partition","matched53_provider","endpoint_counts","caps_unmatched45_cover18","caps_residual24_cover18"])c+="#print axioms "+n+"\n";
c+="end W20ScalarT240."+ns+"\n";put("Context",c);
metadata.sources=files.length;metadata.prints=files.reduce((n,f)=>n+(f.text.match(/^#print axioms /gm)||[]).length,0);
return {files,metadata};
}
