function validateSevenCarry(x,H) {
 const c=[];const check=(name,ok)=>c.push({name,passed:!!ok});
 const header=(s,n)=>{const a=s.indexOf("theorem "+n),b=s.indexOf(":= by",a);if(a<0||b<0)throw Error("Header "+n);return s.slice(a,b+2);};
 const tuple=s=>{const a=s.lastIndexOf("  exact ⟨"),b=s.indexOf("⟩",a);return s.slice(a+9,b).split(",").map(t=>t.trim());};
 const {source,parent,iface,deps,binding,core,commit,atCommit,sources,phase4,phase6,neutral}=x;
 check("candidate full digest",H.sha256(source)==="e4a8b63920de42449ab9fd15dd2c616c019bd1f19baf8c0436b99c90cb4bc592"&&H.utf8(source).length===22950);
 check("exact committed source",source===atCommit);
 check("exact published source tree",commit.tree.sha===binding.tree);
 check("sole published parent",commit.parents.length===1&&commit.parents[0].sha==="46c11b38c3c47a110be0e036b9065adc2cc5c735");
 check("single fixed import",(source.match(/^import .+$/gm)||[]).join("\n")==="import P196.UniformCapLeftTailDynamics.RootEightOpeningSixteenHighPhaseFourRows");
 check("no admitted declarations",!/\b(?:sorry|admit|axiom|unsafe|native_decide)\b/.test(source));
 const oldName="returning_phase10_twelve_one_sixteen_high_phase4_rows",newName="returning_phase10_twelve_one_sixteen_seven_next_carry";
 const oldH=header(parent,oldName),newH=header(source,newName);
 const added=" ∧\n          (F7.headD 0=16 → F7.tail.headD 0=7 →\n            exitCarry F7.tail.tail.reverse 0=1 ∧\n              (Q 9).tail.tail.tail.headD 0=11)";
 check("literal old type retained",newH.replace(added,"").replace(newName,oldName)===oldH);
 const oldT=tuple(parent),newT=tuple(source);
 check("actual old constructor length",oldT.length===160);
 check("actual new constructor length",newT.length===161);
 check("actual complete old constructor preserved",JSON.stringify(newT.slice(0,160))===JSON.stringify(oldT));
 check("author old constructor matches actual",JSON.stringify(oldT)===JSON.stringify(iface.preservation.old_constructor));
 check("author new constructor matches actual",JSON.stringify(newT)===JSON.stringify(iface.preservation.new_constructor));
 for(const e of iface.endpoints){check("complete endpoint "+e.name,source.includes(e.header));check("actual endpoint audit "+e.name,source.includes("#print axioms "+e.name.replace("UniformCapLeftTailDynamics.","")));}
 for(const a of deps.exact_api_snapshots) {
   if(a.accepted_pair){const p=core.pairs.find(z=>z.module===a.module);const canon=z=>JSON.stringify({module:z.module,imports:z.imports,source_sha256:z.source_sha256,object_sha256:z.object_sha256});check("accepted509 tuple "+a.module,!!p&&canon(p)===canon(a.accepted_pair));}
   else {check("pending source remains exact38 "+a.module,typeof sources[a.module]==="string"&&H.sha256(sources[a.module])===a.source_sha256);}
 }
 for(const a of iface.private_apis){const s=sources["P196.UniformCapLeftTailDynamics.RootEightOpeningThirteenTwelvePhaseFourPeel"];check("private stable cons complete header",s.includes(a.header)&&H.sha256(s)===a.source_sha256);}
 for(const [module,s] of [["P196.UniformCapLeftTailDynamics.RootEightPhaseFourFiveComplete",phase4],["P196.UniformCapLeftTailDynamics.RootEightPhaseSixSevenComplete",phase6],["P196.N152CarrySeparation.NeutralRunInverse",neutral]]){const p=core.pairs.find(z=>z.module===module);check("full reused definition source "+module,!!p&&H.sha256(s)===p.source_sha256);}
 check("terminal phase4 target retained",source.includes("phase4Residual C 10=N++[10]")&&source.includes("phase4Residual W c=M++[10]"));
 check("terminal phase6 target retained",source.includes("phase6Residual L 9=H++[4]")&&source.includes("phase6Residual V 17=O++[4]"));
 check("actual nil reverse inlet handled",source.includes("simp [hempty,exitCarry] at hMr"));
 check("both phase4 heads retained",source.includes("c=7 ∨ c=16"));
 check("same original F explicitly identified",source.includes("have hid : F=F7 := by")&&source.includes("(h7word.symm.trans hrow7)"));
 check("same Q9 via original D identity",source.includes("simpa only [hDid] using hd11"));
 return {schema:"p196-independent-source-checks/v1",passed:c.every(z=>z.passed),check_count:c.length,checks:c,execution:{lean:0,checker:0,intake:0,object_reads:0,numerical_enumerations:0}};
}