(function assemble(index,textBySha){
 const text=p=>{const t=textBySha[p.git_blob];if(typeof t!=="string")throw Error("Missing full ordinary body "+p.git_blob);return t;};
 return{texts:Object.fromEntries(Object.entries(index.text_roles).map(([r,p])=>[r,text(p)])),blobs:Object.fromEntries(index.full_primary_bodies.map(p=>[p.git_blob,text(p)])),observations:JSON.parse(text(index.fresh_observations)).entries.map(x=>({...x,metadata:JSON.parse(x.response.structuredContent.content)}))};
})