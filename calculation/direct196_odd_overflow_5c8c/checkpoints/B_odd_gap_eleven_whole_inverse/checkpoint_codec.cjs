"use strict";
const fs=require("node:fs"),path=require("node:path");
function decodeWord(word){return [...word].map(c=>c.charCodeAt(0)-65);}
function loadDataset(repositoryRoot,entry){
 let text;
 if(entry.storage==="whole")text=fs.readFileSync(path.join(repositoryRoot,entry.path),"utf8");
 else{const a=JSON.parse(fs.readFileSync(path.join(repositoryRoot,entry.assembly),"utf8"));text=a.parts.map(p=>fs.readFileSync(path.join(repositoryRoot,p.path),"utf8")).join(a.separator);}
 return JSON.parse(text);
}
function resumeCompleteParents(words,growth,firstParent=0,wordCap=20000){
 const {inverseColumnWords}=require("./inverse_columns.cjs"),children=[],parents=[];
 for(let parent=firstParent;parent<words.length;parent++){
  const r=inverseColumnWords(words[parent],growth,wordCap);
  if(!r.complete)return {complete:false,nextParent:parent,reason:r.reason,children,parents};
  for(const w of r.words){children.push(w);parents.push(parent);}
  if(children.length>wordCap)return {complete:false,nextParent:parent+1,reason:"completed_parent_batch_cap",children,parents};
 }
 return {complete:true,nextParent:words.length,children,parents};
}
module.exports={decodeWord,loadDataset,resumeCompleteParents};

