return function route(row,C){
 const p=row.path,parts=p.split("/"),tail=parts.slice(3).join("/"),g=parts[2],I=C.infrastructure;
 function out(path,status){return {canonical_path:path,status_policy:status};}
 function terminal(name,suffix){const n=name.replace(/\.lean(?:\.txt)?$/,"").replace(/(?:Actual|Algebra|Rejected0409)$/,"");const base=C.terminal_subjects[n];if(!base)throw Error("unclassified terminal module "+name);return base+"/source-history/"+suffix+"/"+name;}
 function firstModule(name){
  const n=name.replace(/\.lean(?:\.txt)?$/,"");
  if(n.startsWith("Actual196SourceNine"))return "source-nine/"+(n.includes("ReversePair")?"reverse-seventh-pair":n.includes("NinthNine")?"ninth-nine":n.includes("SelectedNinth")?"selected-ninth":"eighth-column");
  if(n.includes("OneThreeSixEightThirteenSeventeenIncoming"))return "one-three-six-eight-thirteen-seventeen/incoming-family";
  if(n.includes("TenElevenFourThirteen"))return "ten-eleven-four-thirteen-obstruction";
  if(n.includes("JZeroCaseThree"))return "c2-b-one/j-zero/third-form";
  if(n.includes("JZeroCaseFour"))return "c2-b-one/j-zero/fourth-form";
  if(n.includes("JZeroCaseOne"))return "c2-b-one/j-zero/first-form-growing";
  if(n.includes("JZeroFirstGrowing"))return "c2-b-one/j-zero/first-form-growing/"+(n.includes("NinePort")?"ninth-port":"eighth-column");
  if(n.includes("HNine")||n.includes("InnerNine"))return "c2-b-one/nongrowing/nine-history/"+(n.includes("Eighth")?"eighth-column":"seventh-column");
  throw Error("unclassified first-hit module "+name);
 }
 if(p.startsWith(".github/workflows/")){
  const s=C.workflows[parts[2]];if(!s)throw Error("unknown workflow "+p);
  return out(I+"/"+s+"/workflow-history/4bd03b54073c/WORKFLOW.yml","workflow");
 }
 if(g==="494839-native59-sources")return out(terminal(parts.at(-1),"original59-unactivated"),"native59");
 if(g==="494839-native59"){
  if(tail.startsWith("author/sources/"))return out(terminal(parts.at(-1),"original59-unactivated"),"native59");
  if(tail.startsWith("input-custody/")){const sha=parts.at(-1);return out(I+"/terminal-carry/original59/input-custody/"+sha[0]+"/"+sha,"native59");}
  return out(I+"/terminal-carry/original59/frozen-preparation/"+tail,"native59");
 }
 if(g==="2fda-native-symbolic"){
  const sub=parts[3],rest=parts.slice(4).join("/"),cp=sub.match(/^checkpoint162_cp(164|165|166)$/),hosted=sub.match(/^checkpoint162_hosted(097|098|099|100)$/);
  if(cp){
   const folder=parts[4];
   if(C.first_folders[folder])return out(C.first_hit+"/"+C.first_folders[folder]+"/continuation"+cp[1]+"/"+parts.slice(5).join("/"),"firsthit");
   if(rest.startsWith("source/P196/"))return out(C.first_hit+"/"+firstModule(parts.at(-1))+"/source-history/continuation"+cp[1]+"/"+parts.at(-1),"firsthit");
   return out(I+"/first-hit-seventeen/research-accounting/continuation"+cp[1]+"/"+rest,"firsthit");
  }
  if(hosted){
   if(rest.startsWith("source/P196/"))return out(C.first_hit+"/"+firstModule(parts.at(-1))+"/source-history/original"+hosted[1]+"-unadmitted/"+parts.at(-1),"firsthit");
   return out(I+"/first-hit-seventeen/original"+hosted[1]+"/through-continuation166/"+rest,"firsthit");
  }
  throw Error("unclassified first-hit packet "+p);
 }
 const def=C.groups[g];if(!def)throw Error("unclassified original group "+g);
 let subpath=tail;
 if(["494839-seventh10-source","494839-terminal69-seventh-seven-excluded"].includes(g)&&/\.lean$/.test(p))subpath="sources/"+parts.at(-1);
 return out(def.path+"/"+subpath,def.status);
};
