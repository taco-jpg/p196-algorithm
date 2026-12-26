function(){
 const P="d4next028736source:",pin=eval(load("second03recover:pin_source"));
 const apply=eval("("+load("d4next512result:apply_groups_source")+")");
 const cp="research/checkpoints/e8-d4-next028736-split32-source-v1";
 const childTemplate=load(P+"previous_child"), facadeTemplate=load(P+"previous_facade");
 const originals=load(P+"selected_original_sources"),sources=[],derivatives=[],originalDerivatives=[];
 const z=n=>String(n).padStart(6,"0");
 const oldStarts=[28224,28256,28288,28320];
 function add(text,start,count,role,parentModule){
  const module="P196.NeutralNineCap.DepthChainProduction.Depth4.Split"+(count===32?"32":"128")+"V1.Source"+z(start)+"Count"+z(count);
  const path="sources/"+module.replaceAll(".","/")+".lean";
  const imports=[...text.matchAll(/^import (\S+)$/gm)].map(x=>x[1]);
  const entry={path,module,source_plan_path:"research/checkpoints/e8-prefix-certificate-recovery/"+path,role,...pin(text),mode:"100644",range:{start,count,end_exclusive:start+count},endpoint:module.slice(5)+".valid",imports,private_decisions:count===32?1:0,typed_joins:count===128?3:0,parent_original_module:parentModule,text};
  if(!text.includes("namespace "+module.slice(5)+"\n")||!text.endsWith("end "+module.slice(5)+"\n"))throw Error("namespace "+module);
  sources.push(entry);store(P+"source:"+module,{text,...pin(text)});
  return entry;
 }
 for(let b=0;b<4;b++){
  const start=28736+128*b,parentModule="P196.NeutralNineCap.DepthChainProduction.Depth4.Split128V1.Source"+z(start)+"Count000128";
  for(let j=0;j<4;j++){
   const at=start+32*j;
   const result=apply(childTemplate.text,[
    ["cohort interval comment","[28224,28736)","[28736,29248)"],
    ["child namespace","Split32V1.Source028224Count000032","Split32V1.Source"+z(at)+"Count000032"],
    ["closed natural interval"," 28224 32"," "+at+" 32"]
   ]);
   const source=add(result.text,at,32,"NEW32_CHILD_UNCOMPILED",parentModule);
   derivatives.push({module:source.module,template_role:"ACCEPTED32_CHILD",...result,text:undefined});
  }
  const groups=oldStarts.map((s,j)=>["child "+j+" import and proof reference","Split32V1.Source"+z(s)+"Count000032","Split32V1.Source"+z(start+32*j)+"Count000032"]);
  groups.push(["original128 namespace","Split128V1.Source028224Count000128","Split128V1.Source"+z(start)+"Count000128"]);
  groups.push(["left and whole natural interval"," 28224 "," "+start+" "],["right-half natural interval"," 28288 "," "+(start+64)+" "]);
  const result=apply(facadeTemplate.text,groups);
  const source=add(result.text,start,128,"ORIGINAL_NAME128_TYPED_FACADE_UNCOMPILED",parentModule);
  derivatives.push({module:source.module,template_role:"ACCEPTED128_TYPED_FACADE",...result,text:undefined});
  const old=originals.find(x=>x.module===source.module);if(!old)throw Error("missing original");
  const importsOf=t=>t.slice(0,t.indexOf("\n\n")+2);
  const commentOf=t=>t.slice(t.indexOf("/-!"),t.indexOf("-/")+2);
  const privateOf=t=>t.slice(t.indexOf("private theorem"),t.indexOf("theorem valid"));
  const proofOf=t=>t.slice(t.indexOf("\n",t.indexOf("theorem valid"))+1,t.indexOf("\n#print axioms"));
  const originalInverse=apply(old.text,[
   ["imports",importsOf(old.text),importsOf(source.text)],
   ["source comment",commentOf(old.text),commentOf(source.text)],
   ["private32 typed joins",privateOf(old.text),privateOf(source.text)],
   ["public proof body",proofOf(old.text),proofOf(source.text)]
  ]);
  if(originalInverse.text!==source.text)throw Error("original facade derivation "+source.module);
  const header=t=>t.slice(t.indexOf("theorem valid"),t.indexOf("\n",t.indexOf("theorem valid")));
  const footer=t=>t.slice(t.indexOf("#print axioms"));
  if(header(old.text)!==header(source.text)||footer(old.text)!==footer(source.text))throw Error("public interface "+source.module);
  originalDerivatives.push({module:source.module,original:old.pin,derived:pin(source.text),header:header(source.text),footer:footer(source.text),...originalInverse,text:undefined});
 }
 store(P+"config",{checkpoint:cp,parent:"430a80a4e0f265196233350450e6fec80cdcc0c3",parent_tree:"819fe462fc30a47f9916eae632bc0abd1cc27960",scope:{start:28736,end_exclusive:29248,unique_indices:512,original128_sources:4,new32_children:16,new128_facades:4,modules:20,endpoints:20,private_decisions:16,typed_joins:12,external_imports:203,actual_input_pairs:646}});
 store(P+"sources",sources);
 store(P+"derivatives",{template_derivatives:derivatives,original_four_facade_derivatives:originalDerivatives,group_counts:{child:derivatives.filter(x=>x.template_role==="ACCEPTED32_CHILD").reduce((s,x)=>s+x.groups.length,0),facade:derivatives.filter(x=>x.template_role==="ACCEPTED128_TYPED_FACADE").reduce((s,x)=>s+x.groups.length,0),original_facade:originalDerivatives.reduce((s,x)=>s+x.groups.length,0)}});
 return {count:sources.length,source_bytes:sources.reduce((s,x)=>s+x.bytes,0),group_counts:load(P+"derivatives").group_counts,first:sources[0],last:sources.at(-1)};
}
