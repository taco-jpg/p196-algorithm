function loadCompleteReviewInputs(readText,H){
 const pin=(text,expected)=>{const p=H(text);if(p.bytes!==expected.bytes||p.sha256!==expected.sha256||p.git_blob!==expected.git_blob)throw Error("Review input identity mismatch");return text;};
 const manifest=JSON.parse(readText("REVIEW_INPUTS_MANIFEST.json"));
 if(manifest.schema!=="p196-complete-text-deduplicated-review-inputs-v1")throw Error("Input schema");
 const input=JSON.parse(pin(readText(manifest.metadata.file),manifest.metadata)),texts=[];
 for(const item of manifest.strings){
  let next=0;const parts=[];
  for(const part of item.parts){
   const text=pin(readText(part.file),part);
   if(part.character_start!==next||part.character_end!==next+text.length)throw Error("Text part boundary");
   parts.push(text);next=part.character_end;
  }
  const text=parts.join("");
  if(next!==item.characters)throw Error("Whole text character count");
  pin(text,item);if(item.id!==texts.length)throw Error("Text identity order");texts.push(text);
 }
 if(texts.length!==manifest.unique_texts||manifest.references.length!==manifest.total_references)throw Error("Input dictionary accounting");
 const seen=new Set();
 for(const ref of manifest.references){
  const key=JSON.stringify(ref.path);if(seen.has(key))throw Error("Duplicate replacement path");seen.add(key);
  if(!Number.isInteger(ref.text)||ref.text<0||ref.text>=texts.length||ref.path.length===0)throw Error("Input reference");
  let parent=input;for(const part of ref.path.slice(0,-1)){if(!Object.hasOwn(parent,part))throw Error("Missing input path");parent=parent[part];}
  const leaf=ref.path.at(-1);if(!Object.hasOwn(parent,leaf)||parent[leaf]!==null)throw Error("Input placeholder");parent[leaf]=texts[ref.text];
 }
 pin(JSON.stringify(input),manifest.whole_input_json);
 return input;
}
