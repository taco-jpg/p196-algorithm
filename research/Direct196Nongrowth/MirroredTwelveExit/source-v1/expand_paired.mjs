export const makePairedExpander = function(definitions) {
  const body=name=>definitions[name].slice(definitions[name].indexOf(":=")+2).trim();
  const subst=(text,values)=>text.replace(/\b(e|u|E|L|k|j|start|selected)\b/g,x=>Object.hasOwn(values,x)?`(${values[x]})`:x);
  const frame=(e,u,E,L,k)=>"(\n"+subst(body("MirroredPairFrame"),{e,u,E,L,k})+"\n)";
  const point=(u,L,j)=>"(\n"+subst(body("MirroredNinePoint"),{u,L,j})+"\n)";
  const pair=(e,u,E,L,k)=>"(\n"+subst(body("MirroredPairProfile"),{e,u,E,L,k})+"\n)";
  const third=(u,L)=>`nextColumns (nextColumns (nextColumns (${u}) (${L})) (${L})) (${L})`;
  const selected=(u,L,start,t)=>{
    let x=subst(body("MirroredSelectedExit"),{u,L,start,selected:t});
    x=x.replace(`MirroredThirdRow (${u}) (${L})`,third(u,L));
    return "(\n"+x+"\n)";
  };
  const record=(e,u,E,L,t,k)=>`(\n${frame(e,u,E,L,k)} ∧ (${k})+2<(${E}) ∧ (${k})+2<(${t}) ∧\n${pair(e,u,E,L,k)}\n)`;
  const stop=(e,u,E,L,k,t,n)=>`(
  let previous := (${k})+2*(${n})
  let stop := previous+1
  ${frame(e,u,E,L,"previous")} ∧
  stop≤(${t}) ∧ stop+1<(${E}) ∧ (${u}) stop≠9 ∧
  (∀ r, r<(${n}) → ${record(e,u,E,L,t,`(${k})+2*r`)}) ∧
  (∀ j, (${k})<j → j<stop → ${point(u,L,"j")}) ∧
  ((stop<(${t}) ∧ (${third(u,L)}) stop=9) ∨
    (stop=(${t}) ∧
      ((${third(u,L)}) stop=10 ∨
       (${third(u,L)}) stop=11 ∨ (${third(u,L)}) stop=14)))
)`;
  return {frame,point,pair,third,selected,record,stop};
};
