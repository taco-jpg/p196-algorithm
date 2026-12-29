
return {
 splitDeclaration(text,name){
  const start=text.indexOf("theorem "+name+"\n");
  if(start<0||text.indexOf("theorem "+name+"\n",start+1)>=0)throw Error("Unique theorem "+name);
  const proof=text.indexOf(" := by\n",start);
  if(proof<0)throw Error("Proof boundary "+name);
  const wholeHeader=text.slice(start,proof);
  let depth=0,colon=-1;
  for(let j=("theorem "+name).length;j<wholeHeader.length;j++){
   const c=wholeHeader[j];
   if("([{".includes(c))depth++;
   else if(")]}".includes(c))depth--;
   else if(c===":"&&depth===0){colon=j;break;}
  }
  if(colon<0)throw Error("Telescope boundary "+name);
  return{start,proof,wholeHeader,telescope:wholeHeader.slice(0,colon+1),conclusion:wholeHeader.slice(colon+1),prolog:text.slice(0,start),proofAndTail:text.slice(proof)};
 },
 selectedExit(conclusion){
  const q=conclusion.lastIndexOf("∃ exit,");
  if(q<0)throw Error("Selected exit absent");
  const start=q+"∃ exit,".length;let depth=0,end=-1;
  for(let j=start;j<conclusion.length;j++){
   const c=conclusion[j];
   if("([{".includes(c))depth++;
   else if(")]}".includes(c)){if(depth===0){end=j;break;}depth--;}
  }
  if(end<0)throw Error("Selected exit boundary");
  return{start,end,prefix:conclusion.slice(0,start),body:conclusion.slice(start,end),suffix:conclusion.slice(end)};
 },
 replaceIndex(text,from,to){return text.replace(new RegExp("\\b"+from+"\\b","g"),to);}
};
