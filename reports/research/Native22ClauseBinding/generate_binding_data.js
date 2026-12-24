"use strict";
function generateBindings(classified) {
 const fin=n=>"⟨"+n+", by decide⟩", list=xs=>"["+xs.join(", ")+"]";
 const sample=w=>"⟨"+list(w[0])+", "+fin(w[1])+"⟩";
 function atom(a) {
  const [t,...v]=a;
  if(t==="s")return "Atom.s "+list(v[0])+" "+fin(v[1]);
  if(t==="accept")return "Atom.accept "+sample(v);
  if(t==="monitor")return "Atom.monitor "+fin(v[0])+" .m"+v[1];
  return "Atom."+t+" "+v.map(fin).join(" ");
 }
 const header="import P196.FoldedDFAMonitor.NativeEncodingCompleteness.ClauseRules\n\nnamespace Agent104.DFASafety.Native22ClauseBinding\nopen Agent104.DFASafety.NativeCNF\nset_option Elab.async false\nset_option maxRecDepth 100000\nset_option maxHeartbeats 0\n\n";
 const treeSource=["/-! Exact typed binding of the12,063 selected original DIMACS variables.\nKeys are zero-based original IDs. Missing IDs receive a total default;\nevery selected clause is separately checked against its full typed rule. -/","inductive BindingTree where","  | empty","  | node (key : Nat) (value : Atom 22) (left right : BindingTree)","",
 "def BindingTree.lookup : BindingTree → Nat → Atom 22",
 "  | .empty, _ => Atom.accept ⟨[], ⟨0, by decide⟩⟩",
 "  | .node key value left right, index =>",
 "      if index = key then value else",
 "        if index < key then left.lookup index else right.lookup index",""];
 let next=0;
 function inline(rows) {
  if(!rows.length)return "BindingTree.empty";
  const m=Math.floor(rows.length/2),r=rows[m];
  return "(BindingTree.node "+r.id+" ("+atom(r.atom)+") "+inline(rows.slice(0,m))+" "+inline(rows.slice(m+1))+")";
 }
 function part(rows) {
  if(rows.length<=127) {
   const name="bindingTree"+String(next++).padStart(3,"0");
   treeSource.push("def "+name+" : BindingTree :=\n  "+inline(rows),"");return name;
  }
  const m=Math.floor(rows.length/2),r=rows[m],left=part(rows.slice(0,m)),right=part(rows.slice(m+1));
  const name="bindingTree"+String(next++).padStart(3,"0");
  treeSource.push("def "+name+" : BindingTree :=\n  .node "+r.id+" ("+atom(r.atom)+") "+left+" "+right,"");return name;
 }
 const root=part(classified.variables);
 treeSource.push("def label (index : Nat) : Atom 22 := "+root+".lookup index","","#print axioms label","end Agent104.DFASafety.Native22ClauseBinding","");
 const bindings=header+treeSource.join("\n");
 function rule(r) {
  const [t,...a]=r;
  if(["dTotal","dDistinct","monitorInitial","closureInitial","closureInput","closureEdge","closureShort","closureLong"].includes(t))return "Rule."+t+" "+a.map(fin).join(" ");
  if(["sTotal","sDistinct","sRequired","sForbidden","sTransition"].includes(t))return "Rule."+t+" "+list(a[0])+(a.length>1?" "+a.slice(1).map(fin).join(" "):"");
  if(["acceptForward","acceptBackward"].includes(t))return "Rule."+t+" "+sample(a[0])+" "+fin(a[1]);
  if(["positive","negative"].includes(t))return "Rule."+t+" "+sample(a[0]);
  if(t==="implication")return "Rule.implication "+sample(a[0])+" "+sample(a[1]);
  if(t==="monitorTransition")return "Rule.monitorTransition "+fin(a[0])+" "+fin(a[1])+" .m"+a[2]+" "+fin(a[3]);
  if(t==="monitorTerminal")return "Rule.monitorTerminal "+fin(a[0])+" .m"+a[1]+" "+fin(a[2]);
  throw Error("unrecognized rule "+t);
 }
 const blocks=[];
 for(let offset=0;offset<classified.rules.length;offset+=256) {
  const n=String(blocks.length).padStart(3,"0"),rows=classified.rules.slice(offset,offset+256);
  const text=header+"def rules"+n+" : List (Rule 22) := [\n"+rows.map(r=>"  "+rule(r.rule)).join(",\n")+"\n]\n\nend Agent104.DFASafety.Native22ClauseBinding\n";
  blocks.push({name:n,offset,count:rows.length,source:text,original_clause_ids:rows.map(r=>r.original_id)});
 }
 return{bindings,blocks};
}
if(typeof module!=="undefined")module.exports={generateBindings};
