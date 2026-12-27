function resolveNineInputs(S,read,H){
const fetch=e=>{const t=read(e.relative_path),p=H(t);if(!["bytes","sha256","git_blob"].every(k=>p[k]===e[k]))throw Error("Immutable input "+e.repository_path);return t;};
return {...S.metadata,files:Object.fromEntries(Object.entries(S.file_references).map(([k,e])=>[k,fetch(e)])),targets:S.target_references.map(x=>({module:x.module,source:fetch(x.source),audit:fetch(x.audit),review:fetch(x.review)}))};
}