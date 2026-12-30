"""Locate the source checkout in a published tree or a sibling work directory."""
import os
from pathlib import Path


def source_repo():
    marker = Path('calculation/new_structures/bands/nine-rail-centre-renewal/cert.json')
    override = os.environ.get('P196_REPO')
    if override:
        root = Path(override).expanduser().resolve()
        if not (root / marker).is_file():
            raise FileNotFoundError(f'P196_REPO does not contain the source fixture: {root / marker}')
        return root
    here = Path(__file__).resolve().parent
    for parent in (here, *here.parents):
        if (parent / marker).is_file():
            return parent
    sibling = here.parent / 'p196-algorithm'
    if (sibling / marker).is_file():
        return sibling
    raise FileNotFoundError('Source checkout not found; set P196_REPO to its absolute path.')
