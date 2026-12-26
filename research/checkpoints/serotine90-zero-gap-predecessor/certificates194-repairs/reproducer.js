"use strict";
function repairCertificateSources(doubleSource,fiveSource,structure) {
 const before="  exact Bool.and_eq_true.mpr ⟨hp, Bool.and_eq_true.mpr ⟨hl, hr⟩⟩";
 const after="  change (f pivot && (allStates f left && allStates f right)) = true\n  rw [hp, hl, hr]";
 function one(s){if(s.split(before).length!==2)throw Error("node proof occurrence");return s.replace(before,after);}
 const double=one(doubleSource),defs=new Map(structure.defs);
 const cell=/def cellCheck \(target : StateTree\) \(out : Nat\) \(need : CellFilter\)\n    \(s : FiveState\) : Bool :=\n  \(List\.range 19\)\.all fun x => ([\s\S]*?)\n\ndef stepCheck/.exec(fiveSource);
 if(!cell)throw Error("cell body");
 const atDef="private def cellCheckAt (target : StateTree) (out : Nat) (need : CellFilter)\n    (s : FiveState) (x : Nat) : Bool :=\n  "+cell[1]+"\n\n";
 let intro="private theorem cellCheck_from_columns\n    (target : StateTree) (out : Nat) (need : CellFilter) (s : FiveState)\n";
 for(let i=0;i<19;i++)intro+="    (h"+i+" : cellCheckAt target out need s "+i+" = true)\n";
 intro+="    : cellCheck target out need s = true := by\n  apply List.all_eq_true.mpr\n  intro x hx\n  have hxlt : x < 19 := List.mem_range.mp hx\n  have hcases : "+Array.from({length:19},(_,i)=>"x = "+i).join(" ∨ ")+" := by omega\n  rcases hcases with "+Array(19).fill("rfl").join(" | ")+"\n";
 for(let i=0;i<19;i++)intro+="  · exact h"+i+"\n";
 intro+="\n";
 const helpers="/-- Split one saved cell check into its nineteen original coefficient positions.\nEach decision subgoal retains only the five binary carry choices. -/\n"+atDef+intro;
 function resolve(ast){while(ast.kind==="ref"){ast=defs.get(ast.name);if(!ast)throw Error("missing ref");}return ast;}
 function point(ctx,values){
  const tuple="⟨"+values.join(", ")+"⟩";
  return "(by apply cellCheck_from_columns "+ctx.target+" "+ctx.output+" "+ctx.filter+" "+tuple+" <;> decide)";
 }
 function treeProof(ast,ctx){
  ast=resolve(ast);
  if(ast.kind==="empty")return "(by rfl)";
  if(ast.kind!=="node")throw Error("node kind");
  return "(allStates_node_intro _ _ _ _\n      "+point(ctx,ast.values)+"\n      "+treeProof(ast.left,ctx)+"\n      "+treeProof(ast.right,ctx)+")";
 }
 const edits=[];
 const nodePos=fiveSource.indexOf(before);edits.push({kind:"node_intro_api",offset:nodePos,old:before,new:after});
 const insertion=fiveSource.indexOf("private def cut1_root");
 if(insertion<0)throw Error("insert");
 edits.push({kind:"bounded_column_helper",offset:insertion,old:"",new:helpers});
 const witnesses=[];
 for(const c of structure.leaves){
  const suffix=" := by decide\n",at=c.text.indexOf(suffix);
  if(at<0)throw Error("leaf proof");
  const replacement=" := by\n  exact "+treeProof(defs.get(c.component),c)+"\n";
  edits.push({kind:"leaf_partition",name:c.name,offset:c.offset+at,old:suffix,new:replacement});
  witnesses.push({name:c.name,source_component:c.component,source_states:c.nodes,old_candidate_bound:c.nodes*19*32,new_decision_candidate_bound:32,coefficient_positions:19});
 }
 for(const c of structure.internals){
  const ast=resolve(defs.get(c.component));if(ast.kind!=="node")throw Error("internal");
  const at=c.text.indexOf("(by decide)");
  if(at<0||c.text.indexOf("(by decide)",at+1)>=0)throw Error("internal proof");
  edits.push({kind:"pivot_partition",name:c.name,offset:c.offset+at,old:"(by decide)",new:point(c,ast.values)});
  witnesses.push({name:c.name,source_component:c.component,source_states:1,old_candidate_bound:19*32,new_decision_candidate_bound:32,coefficient_positions:19});
 }
 edits.sort((a,b)=>b.offset-a.offset);
 let five=fiveSource;
 for(const e of edits){if(five.slice(e.offset,e.offset+e.old.length)!==e.old)throw Error("forward span "+e.kind);five=five.slice(0,e.offset)+e.new+five.slice(e.offset+e.old.length);}
 let restored=five;
 for(const e of [...edits].reverse()){if(restored.slice(e.offset,e.offset+e.new.length)!==e.new)throw Error("reverse span "+e.kind);restored=restored.slice(0,e.offset)+e.old+restored.slice(e.offset+e.new.length);}
 if(restored!==fiveSource)throw Error("whole inverse");
 if(double.replace(after,before)!==doubleSource)throw Error("double inverse");
 return {double,five,edits,doubleEdit:{offset:doubleSource.indexOf(before),old:before,new:after},helpers,atDef,intro,witnesses,statistics:{fiveOriginalCellLeafProofs:structure.leaves.length,fiveOriginalPivotProofs:structure.internals.length,oldSourceStatePositions:witnesses.reduce((n,w)=>n+w.source_states,0),oldCoefficientPositions:witnesses.reduce((n,w)=>n+w.source_states*19,0),oldCarryCandidatePositions:witnesses.reduce((n,w)=>n+w.source_states*19*32,0),newWorstDecisionCandidates:32,edits:edits.length}};
}
