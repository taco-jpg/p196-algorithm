function generateModularFiveRow(original) {
  const certNS="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificates";
  const partNS="P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowCertificateParts";
  const declarationLimit=128,kernelSiteLimit=384;
  const begin=original.indexOf("private theorem prefix_one_cut1_root_ok");
  const finalBegin=original.indexOf("theorem five_row_residual_finite_certificate");
  const engineBegin=original.indexOf("inductive StateTree");
  if(begin<0||finalBegin<begin||engineBegin<0)throw Error("Original source boundaries");
  const roots=[
    ["PrefixOne","prefix_one_ok"],["PrefixTwo","prefix_two_ok"],["PrefixThree","prefix_three_ok"],["EnterNine","enter_nine_ok"],
    ["NineClosed","nine_closed_ok"],["TailOne","tail_1_ok"],["TailTwo","tail_2_ok"],["TailThree","tail_3_ok"],
    ["TailFour","tail_4_ok"],["TailFive","tail_5_ok"],["TailSix","tail_6_ok"],["TailSeven","tail_7_ok"]
  ];
  const matches=[...original.slice(begin,finalBegin).matchAll(/^private theorem\s+([A-Za-z_][A-Za-z0-9_']*)\b/gm)].map(m=>({name:m[1],start:begin+m.index}));
  const nameSet=new Set(matches.map(r=>r.name));
  const rows=matches.map((r,i)=>{
    const end=i+1<matches.length?matches[i+1].start:finalBegin,content=original.slice(r.start,end),body=content.slice(content.indexOf(":=")+2);
    const dependencies=[...new Set((body.match(/[A-Za-z_][A-Za-z0-9_']*/g)||[]).filter(n=>nameSet.has(n)&&n!==r.name))];
    return{...r,end,content,dependencies,kernel_sites:(content.match(/\bdecide \+kernel\b/g)||[]).length};
  });
  const by=Object.fromEntries(rows.map(r=>[r.name,r]));
  const memo=new Map();
  function descendants(name){
    if(memo.has(name))return memo.get(name);
    const set=new Set([name]);
    for(const child of by[name].dependencies)for(const n of descendants(child))set.add(n);
    const result=[...set].sort((a,b)=>by[a].start-by[b].start);memo.set(name,result);return result;
  }
  const header=original.slice(original.indexOf("namespace "+certNS),engineBegin);
  const close="\nend "+certNS+"\n";
  const modPath=m=> "lean/"+m.replaceAll(".","/")+".lean";
  const baseRaw=original.slice(0,begin);
  const dataPromotions=[...baseRaw.matchAll(/^private (?:def|theorem)\s+([A-Za-z_][A-Za-z0-9_']*)/gm)].filter(m=>m[1]!=="cellCheckAt").map(m=>({name:m[1],original_offset:m.index,from:"private ",to:""}));
  let data=baseRaw.replace(/^private def (?!cellCheckAt\b)/gm,"def ").replace(/^private theorem cellCheck_from_columns\b/m,"theorem cellCheck_from_columns");
  if(dataPromotions.length!==2948)throw Error("Expected 2947 data exports and one helper export");
  data+=close;
  const modules=[{module:partNS+".Data",path:modPath(partNS+".Data"),role:"shared_original_data_and_engine",imports:["P196.Actual196NongrowthAdjacency.ZeroGapNineFifteenFiveRowGeometry"],exports:dataPromotions.map(r=>r.name),source:data,proof_names:[],kernel_sites:0,creation:{original_range:[0,begin],prefix_replacements:dataPromotions,appended:close}}];
  const familyData=[],globalUsed=new Set();
  function emit(module,imports,names,exports,role,family) {
    names=[...names].sort((a,b)=>by[a].start-by[b].start);
    const exportSet=new Set(exports);
    const fragments=names.map(n=>{
      const r=by[n];if(globalUsed.has(n))throw Error("Proof duplicated "+n);globalUsed.add(n);
      let content=r.content;if(exportSet.has(n)){if(!content.startsWith("private theorem "+n))throw Error("Header "+n);content=content.slice(8);}
      return{name:n,original_start:r.start,original_end:r.end,exported:exportSet.has(n),content};
    });
    const importBlock=imports.map(m=>"import "+m).join("\n")+"\n\n";
    const source=importBlock+header+fragments.map(r=>r.content).join("")+close;
    const row={module,path:modPath(module),role,family,imports,exports,source,proof_names:names,kernel_sites:names.reduce((n,k)=>n+by[k].kernel_sites,0),
      creation:{prefix:importBlock+header,fragments:fragments.map(({content,...r})=>r),suffix:close}};
    modules.push(row);return row;
  }
  for(const [label,root] of roots){
    const familyNames=descendants(root),leaves=[],upper=[];
    function cut(name){
      const ns=descendants(name),sites=ns.reduce((n,k)=>n+by[k].kernel_sites,0);
      if(ns.length<=declarationLimit&&sites<=kernelSiteLimit){leaves.push({root:name,names:ns});return;}
      upper.push(name);
      for(const child of by[name].dependencies)cut(child);
    }
    cut(root);
    const leafModules=[];
    for(let i=0;i<leaves.length;i++){
      const leaf=leaves[i],module=partNS+"."+label+"Part"+String(i).padStart(2,"0");
      leafModules.push(emit(module,[partNS+".Data"],leaf.names,[leaf.root],"independent_certificate_subtree",root));
    }
    let rootModule;
    if(upper.length){
      rootModule=emit(partNS+"."+label+"Root",[partNS+".Data",...leafModules.map(m=>m.module)],upper,[root],"thin_certificate_aggregation",root);
      if(upper.length>declarationLimit||rootModule.kernel_sites>kernelSiteLimit)throw Error("Aggregation over chosen bound");
    } else {
      if(leafModules.length!==1||leafModules[0].exports[0]!==root)throw Error("Direct family export");
      rootModule=leafModules[0];
    }
    familyData.push({label,root,original_proof_count:familyNames.length,original_kernel_sites:familyNames.reduce((n,k)=>n+by[k].kernel_sites,0),leaf_modules:leafModules.map(m=>m.module),aggregation:upper.length?rootModule.module:null,export_module:rootModule.module});
  }
  if(globalUsed.size!==rows.length)throw Error("Uncovered original proof");
  const facadeImports=[partNS+".Data",...familyData.map(r=>r.export_module)];
  const facadePrefix=facadeImports.map(m=>"import "+m).join("\n")+"\n\n"+original.slice(original.indexOf("/-!"),engineBegin);
  const facade=facadePrefix+original.slice(finalBegin);
  modules.push({module:certNS,path:modPath(certNS),role:"original_public_facade",imports:facadeImports,exports:["five_row_residual_finite_certificate","initial_cut_membership"],proof_names:[],kernel_sites:(original.slice(finalBegin).match(/\bdecide \+kernel\b/g)||[]).length,source:facade,creation:{prefix:facadePrefix,original_range:[finalBegin,original.length]}});
  return{schema:"p196-fiverow-modular-source-construction-v1",status:"SOURCE_ONLY_UNCOMPILED_NO_RUNTIME_CLAIM",original_source:"0d5e9df118bdcb0bd0e3707c71fe2cb57244f50b",geometry_source:"ea4012b96675e27403b6cdb61553cc9f2f7bcc42",policy:{maximum_private_certificate_declarations_per_proof_unit:declarationLimit,maximum_kernel_tactic_sites_per_proof_unit:kernelSiteLimit,source_options_unchanged:true,resources_unchanged:true,no_eager_key_change:true,no_tactic_body_change:true},original_proof_interval:[begin,finalBegin],private_proof_count:rows.length,private_proof_kernel_sites:rows.reduce((n,r)=>n+r.kernel_sites,0),data_promotions:dataPromotions,families:familyData,modules};
}
