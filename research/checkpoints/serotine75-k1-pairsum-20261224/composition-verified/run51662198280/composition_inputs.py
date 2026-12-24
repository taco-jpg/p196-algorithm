"""Add only bounded base64 carrier decoding to the unchanged pinned transport."""
from pathlib import Path
import base64,hashlib
from runtime_inputs import Inputs as OriginalInputs,relative,check


class Inputs(OriginalInputs):
    def fetch(self,spec,target,expected,maximum):
        if spec['kind']!='carrier_base64':
            return super().fetch(spec,target,expected,maximum)
        source=self.checkout/relative(spec['path'])
        if source.stat().st_size>spec['encoded_limit_bytes']:
            raise RuntimeError('Encoded dependency carrier exceeds its declared cap')
        raw=source.read_bytes()
        compact=raw.replace(b'\r',b'').replace(b'\n',b'')
        data=base64.b64decode(compact,validate=True)
        if len(data)>maximum or len(data)!=spec['decoded_bytes']:
            raise RuntimeError('Decoded dependency carrier size mismatch')
        if hashlib.sha256(data).hexdigest()!=expected:
            raise RuntimeError('Decoded dependency carrier hash mismatch')
        target=Path(target);target.parent.mkdir(parents=True,exist_ok=True)
        with target.open('xb') as stream:stream.write(data)
        check(target,expected)
        self.records.append({'provider':spec,'sha256':expected,'bytes':len(data),
            'encoded_sha256':hashlib.sha256(raw).hexdigest(),'encoded_bytes':len(raw),
            'decoding':'RFC4648 strict after CR/LF removal'})
        return target
