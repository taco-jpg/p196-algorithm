async function reproduceV1Review(refs,chain,readText,H){
async function raw(ref){const text=await readText(ref),pin=H(text);if(pin.bytes!==ref.bytes||pin.sha256!==ref.sha256||pin.git_blob!==ref.git_blob)throw Error("Immutable input mismatch "+ref.path);return text;}
const source=await raw(refs.source),audit=await raw(refs.audit),parent=await raw(refs.parent);
const api=JSON.parse(await raw(refs.api)),extension=JSON.parse(await raw(refs.extension)),receipt=JSON.parse(await raw(refs.receipt));
const finite=v1FiniteReview(),types=v1TypeReview(source,audit,parent,H),authority=v1AuthorityReview({api,extension,receipt,typeReport:types,parent,sourceActual:chain.source,authorActual:chain.author,finalActual:chain.final},H);
if([finite,types,authority].some(r=>r.status!=="PASS"||r.failed!==0))throw Error("Independent review failed");
return {status:"SOURCE_API_PASS_NATIVE_PENDING",checks_passed:finite.passed+types.passed+authority.passed,checks_failed:0,finite,types,authority,native_acceptance:false};
}
