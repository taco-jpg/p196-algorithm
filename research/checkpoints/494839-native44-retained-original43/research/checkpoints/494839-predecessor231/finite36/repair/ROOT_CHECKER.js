function reviewFinite36RepinFix(H, oldText, newText, inverse, graph, docs) {
 const checks=[];const ck=(name,pass)=>{checks.push({name,pass:!!pass});};
 const same=(a,b)=>JSON.stringify(a)===JSON.stringify(b);
 ck("baseline exact pin",same(H.pin(oldText),inverse.baseline));
 ck("current exact pin",same(H.pin(newText),inverse.current));
 const before=inverse.changed_expression.before,after=inverse.changed_expression.after;
 ck("single old expression",oldText.split(before).length===2);
 ck("single current expression",newText.split(after).length===2);
 ck("complete inverse",newText.replace(after,before)===oldText);
 ck("only one expression operation",inverse.operations===1);
 ck("whole old case",oldText.includes(inverse.whole_case.before));
 ck("whole current case",newText.includes(inverse.whole_case.after));
 ck("whole case inverse",inverse.whole_case.after.replace(after,before)===inverse.whole_case.before);
 ck("guard first",after.startsWith("                order = guard_names + ("));
 ck("same exact document tuple",before.replace(" + guard_names","")===after.replace("guard_names + ",""));
 const names=graph.documents.map(x=>x.name),byPin=new Map(graph.documents.map(x=>[x.pin.git_blob,x]));
 const actual={};for(const name of names){const doc=docs[name];ck("document pin:"+name,same(H.pin(doc.text),doc.pin));const deps=new Set();
  function walk(v){if(!v||typeof v!=="object")return;if(!Array.isArray(v)&&Object.keys(v).length===3&&typeof v.git_blob==="string"){const candidate=byPin.get(v.git_blob);if(candidate&&v.bytes===candidate.pin.bytes&&v.sha256===candidate.pin.sha256)deps.add(candidate.name);}for(const x of Object.values(v))walk(x);}
  walk(doc.value);deps.delete(name);actual[name]=[...deps].sort();ck("actual pin graph:"+name,same(actual[name],[...graph.graph[name]].sort()));
 }
 const back=order=>{const pos=new Map(order.map((x,i)=>[x,i]));return Object.entries(actual).flatMap(([dependent,deps])=>deps.filter(prerequisite=>pos.get(prerequisite)>=pos.get(dependent)).map(prerequisite=>({dependent,prerequisite})));};
 ck("same twelve documents",names.length===12&&same([...graph.old_order].sort(),[...names].sort())&&same([...graph.new_order].sort(),[...names].sort()));
 const oldBack=back(graph.old_order),newBack=back(graph.new_order);ck("old six forward dependencies",oldBack.length===6);ck("new zero forward dependencies",newBack.length===0);
 const edgeSet=xs=>xs.map(x=>x.dependent+" -> "+x.prerequisite).sort();ck("old graph published",same(edgeSet(oldBack),edgeSet(graph.old_back_edges)));ck("new graph published",same(edgeSet(newBack),edgeSet(graph.new_back_edges)));
 return {schema:"p196-finite36-repin-order-root-comparison-v1",checks,failures:checks.filter(x=>!x.pass),actual_graph:actual,old_back_edges:oldBack,new_back_edges:newBack,scope:"Pure source and exact metadata comparison; no fixture, native, or original-endpoint execution."};
}
