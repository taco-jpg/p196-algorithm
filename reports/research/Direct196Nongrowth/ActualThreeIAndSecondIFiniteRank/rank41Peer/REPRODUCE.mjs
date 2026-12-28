// Unexecuted reproducer for this bounded source/data/API review only.
// Supply fetchBlob(sha) returning exact UTF-8 text. No function runs on import.
export async function reproduce(fetchBlob) {
  const inputPin = {"bytes":617598,"sha256":"e2315a9cdba76512454e887ab22313d7658b6e67580591c2aaef9cd426c6036c","git_blob":"b82fc29d309efa782f3729f1b0f5058e06b50c54","genuine_create":true,"full_readback":true,"reader":387};
  const checkerPin = {"bytes":26633,"sha256":"d910a23b8f692f8c7f1c6131f9e8701ca4c985baecc0a0f2edd0694b594e7297","git_blob":"e0300e51365e44084e1c3c5c7a2ec665c0c19113","genuine_create":true,"full_readback":true,"reader":387};
  const reportPin = {"bytes":426944,"sha256":"58ac7afa5f878c2ed6f14e52e056d475fcba863e60aaf6855f00dd644b51f3ff","git_blob":"b1055f3d192ba1b6207df9fd31398ea5d34035b8","genuine_create":true,"full_readback":true,"reader":387};
  const [inputRaw, checkerRaw] = await Promise.all([fetchBlob(inputPin.git_blob), fetchBlob(checkerPin.git_blob)]);
  const input = JSON.parse(inputRaw);
  const { H, U } = new Function(input.files.utilities.raw + ';return {H,U};')();
  const equalPin = (raw, p) => { const q = H.textPin(raw); return ['git_blob','bytes','sha256'].every(k => q[k] === p[k]); };
  if (!equalPin(inputRaw, inputPin) || !equalPin(checkerRaw, checkerPin)) throw Error('Exact input/checker pin mismatch');
  const result = new Function(checkerRaw + ';return review;')()(input, H, U);
  const reportRaw = JSON.stringify(result, null, 2) + '\n';
  if (!equalPin(reportRaw, reportPin)) throw Error('Independent report differs from selected saved output');
  return { result, reportRaw, pin: reportPin };
}
