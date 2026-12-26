function buildZ12FiniteFromSaved(generator,data,label,supportText){
 const digit=data.digit;if(![1,2].includes(digit)||label!==({1:"One",2:"Two"})[digit])throw Error("branch identity");
 function once(s,a,b){if(s.split(a).length!==2)throw Error("unique fragment "+a.slice(0,80));return s.replace(a,b);}
 let modified=generator;
 const start=modified.indexOf('  files["Terminal20TwelfthSixGuards.lean.txt"]='),stop=modified.indexOf("  const specs=[",start);
 if(start<0||stop<start)throw Error("guard definition region");modified=modified.slice(0,start)+modified.slice(stop);
 modified=once(modified,',\n    {key:"shared",base:"Terminal36TwelfthOneTwoSix",ns:"Terminal36TwelfthOneTwoSixLevels",prefix:"shared",guard:"lateGuard",stages:shared.stages}',"");
 const cut=modified.indexOf("  const sharedRows=shared.stages[0].states;");if(cut<0)throw Error("shared block");
 modified=modified.slice(0,cut)+"  return{files,partitions,treeRecords};\n}";
 const raw=eval("("+modified+")")(data,null,{});
 const rename=s=>s.replaceAll("Terminal21TwelfthSix","Terminal21Twelfth"+label).replaceAll("Terminal20TwelveTwelfthSix","Terminal20TwelveTwelfth"+label).replaceAll("[6,7,8,9,10,11,12,13,14,15,16]","["+data.short_choices.join(",")+"]");
 const files={["Terminal20TwelveTwelfth"+label+"Support.lean.txt"]:supportText};
 for(const[n,s]of Object.entries(raw.files))files[rename(n)]=rename(s);
 const root="Terminal21Twelfth"+label;
 files[root+"ThirdToShared.lean.txt"]="import P196.W20ScalarT240."+root+"ThirdTree36\nimport P196.W20ScalarT240.Terminal36TwelfthOneTwoSixBranches\n\nnamespace W20ScalarT240."+root+"ThirdToShared\nopen PrefixTreeMembership "+root+"ThirdLevels Terminal36TwelfthOneTwoSixLevels\nset_option autoImplicit false\nset_option Elab.async false\n\ntheorem third36_eq_branch"+label+" : tAt36=branch"+label+"36 := by\n  rfl\n\n#print axioms third36_eq_branch"+label+"\nend W20ScalarT240."+root+"ThirdToShared\n";
 if(raw.partitions.length!==62||raw.treeRecords.length!==65)throw Error("phase shape");
 for(const key of ["first_cover","second_cover"])if(data[key].stages.at(-1).states.length!==0)throw Error("empty endpoint");
 if(data.third_cover.stages.at(-1).phase!==36)throw Error("shared entry");
 return{files,partitions:raw.partitions.map(p=>({...p,module:rename(p.module)})),trees:raw.treeRecords.map(p=>({...p,module:rename(p.module),namespace:rename(p.namespace)}))};
}
