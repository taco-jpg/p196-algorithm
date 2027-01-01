async function runSavedObserver33Case(X,name){
 const prefix=X.source.slice(0,X.source.indexOf("async function observeOriginalGuard33("));
 if(!prefix.includes("function decodeUtf8Strict"))throw Error("Exact inherited helper prefix");
 const H=Function(prefix+";return {utf8,bytesPin,textPin,canonical,equal,decodeUtf8Strict};")();
 const run=Function(X.runner+";return runGuard33ChangedCase;")();
 return await run(X.source,X.plan,X.planPin,H,X.baseFixture,X.fixture30,X.fixture31,X.fixture32,X.adapter,X.manifest,X.controller,name);
}