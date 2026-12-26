function deriveSevenCompanions(baselines,specs,H){
 const oldSlug="outer-five-third-growth-controls",newSlug="actual-incoming-prefix-exclusions";
 const files={},journal={schema:"p196-seven-incoming-prefix-five-companion-complete-inverse-v1",status:"SOURCE_ONLY_NATIVE_PENDING",files:[]};
 const fileNames={preflight:"preflight.py",checker:"check.py",collector:"collect_evidence.py",importedRunner:"run_imported_audits.py",workflow:"workflow.yml"};
 for(const label of ["preflight","checker","collector","importedRunner","workflow"]){
  let current=baselines[label];const before=current,stages=[];
  function replace(name,oldText,newText){
   if(oldText===newText)throw new Error("empty mutation");
   const positions=[];let p=0;while((p=current.indexOf(oldText,p))>=0){positions.push(p);p+=oldText.length;}
   if(!positions.length)throw new Error("missing "+label+" "+name);
   for(let occurrence=0;occurrence<positions.length;occurrence++){
    const at=positions[occurrence]+occurrence*(newText.length-oldText.length),s=current;
    if(s.slice(at,at+oldText.length)!==oldText)throw new Error("position drift "+label+" "+name);
    current=s.slice(0,at)+newText+s.slice(at+oldText.length);
    stages.push({name,occurrence_index:occurrence,occurrences_in_replacement:positions.length,
      position:at,before:oldText,after:newText,before_git_blob:H.git(s),after_git_blob:H.git(current)});
   }
  }
  replace("current packet/runtime slug",oldSlug,newSlug);
  for(const [name,b,a]of specs[label])replace(name,b,a);
  if(label==="workflow"){
   const pins={preflight:"f39d64edc8a78533b40e2b4e3f6d4aa31a888aba",checker:"a533511ab4bea20bf1cab8a8939a899c0469c228",collector:"e4f409182a420cf7bd5f637ec3938ad0e3cc2b7c",importedRunner:"b301dd06b566756a26c03f2bf9afc7d0245a43cb"};
   for(const [k,p]of Object.entries(pins))replace("exact "+fileNames[k]+" pin",p,H.git(files[k]));
  }
  files[label]=current;journal.files.push({label,path:fileNames[label],before_git_blob:H.git(before),after_git_blob:H.git(current),before,after:current,stages});
 }
 return {files,pins:Object.fromEntries(Object.entries(files).map(([k,s])=>[k,H.git(s)])),journal};
}