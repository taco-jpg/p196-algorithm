function deriveSuffixSupport(base,current) {
 const P=pinText,files={...current.files},supportRecipes=[];
 function edit(path,before,after,label,count=1){const raw=files[path],n=raw.split(before).length-1;if(n!==count)throw Error(label+": expected "+count+", got "+n);files[path]=raw.split(before).join(after);supportRecipes.push({path,label,count,before,after,input:P(raw),output:P(files[path])});}
 const exporter=files["export_console_evidence.py"],a=exporter.indexOf("ALLOWLIST = ("),b=exporter.indexOf("\n)\n",a)+3;
 if(a<0||b<3)throw Error("Literal exporter inventory missing");
 const old=[...exporter.slice(a,b).matchAll(/\("([^"]+)", (\d+)\)/g)].map(m=>[m[1],+m[2]]);
 if(old.length!==77)throw Error("Expected complete original77 inventory");
 const removed=old.filter(([name])=>name.includes("ElevenFiveFourMirroredNext"));
 const selected=old.filter(([name])=>!name.includes("ElevenFiveFourMirroredNext")).map(([name,cap])=>[name.replace("/modules/01-ElevenFiveFourMirroredEightOneIncoming/","/modules/00-ElevenFiveFourMirroredEightOneIncoming/").replace("/modules/02-ElevenFiveFourMirroredFourNineInlet/","/modules/01-ElevenFiveFourMirroredFourNineInlet/").replace("/modules/03-ElevenFiveFourMirroredSevenFiveReturn/","/modules/02-ElevenFiveFourMirroredSevenFiveReturn/"),cap]);
 const insertIndex=selected.findIndex(([name])=>name.endsWith("/provenance/SOURCE_VALIDATION.json"))+1;
 selected.splice(insertIndex,0,...["ACCEPTED_PREFIX.json","PHYSICAL4_PREFIX_VALIDATION.json","PHYSICAL4_PREFIX_COPY_RECEIPT.json"].map(name=>["r91-mirrored-physical-four-prepare/packet/provenance/"+name,262144]));
 if(selected.length!==65||new Set(selected.map(([n])=>n)).size!==65||removed.length!==15)throw Error("Suffix exporter inventory differs");
 const span="ALLOWLIST = (\n"+selected.map(([name,cap])=>"    ("+JSON.stringify(name)+", "+cap+"),").join("\n")+"\n)\n";
 edit("export_console_evidence.py",exporter.slice(a,b),span,"65 literal suffix export members; original prefix is copy-only");
 edit("export_console_evidence.py","Read only the literal four-new-module evidence allowlist and emit bounded exact bytes.","Read only the literal three-new-module and prefix-copy evidence allowlist and emit bounded exact bytes.","export scope documentation");
 for(const [before,after,label]of[
  ["name: Serotine91 Mirrored Physical Four Full8","name: Serotine91 Mirrored Physical Suffix Three Full6","workflow title"],
  ["Validate two original contexts and copy3 accepted imports then prepare4 full8 targets","Validate original old3 and admitted MirroredNext copies then prepare3 full6 targets","preparation step label"],
  ["Compile4 new targets replay each same object and audit all8 complete endpoints","Compile3 new targets replay each same object and audit all6 complete endpoints","native step label"]
 ])edit("workflow.template.yml",before,after,label);
 return{...current,files,supportRecipes,export_allowlist:selected,original_export_members_removed_from_current_scope:removed};
}
