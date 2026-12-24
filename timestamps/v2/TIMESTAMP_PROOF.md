# Cryptographic Timestamp Proof — paper_3d-ising-massive-continuum-limit (v2)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-massive-continuum-limit (v2)`
- **Proof Package Generated:** `2026-12-24 05:06:30 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `e0cef39736a3d0db4a766ab2b9a31d23fc68f230de9354471fb8cbd925c37562`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-24 05:06:24 UTC** (signed by DigiCert, serial `0x2A9A2FA818B2BB4D3D9AD34F2A7FD19B`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-24 05:06 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `3d_ising_massive_continuum_limit_v2.pdf` | 849,095 | `6929c43f8492997dbec714565bf249e753898b4bf2af4f54346ae4c56410d1fd` |
| `3d_ising_massive_continuum_limit_v2.tex` | 178,064 | `8c80189e4388c7ababb1a367c71e99e8c6b613d8b9c1ac386bdea8776e5a05d6` |
| `3d_ising_massive_continuum_limit_v2_source.zip` | 59,622 | `07887b3178498a8fdb2c15616c2bb27693d3ce3aef66bac44adeadab2abde932` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `e0cef39736a3d0db4a766ab2b9a31d23fc68f230de9354471fb8cbd925c37562`) at **`2026-12-24 05:06:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_massive_continuum_limit_v2.pdf.tsr` certifies `3d_ising_massive_continuum_limit_v2.pdf` (SHA-256 `6929c43f8492997dbec714565bf249e753898b4bf2af4f54346ae4c56410d1fd`) at **`2026-12-24 05:06:24 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `e0cef39736a3d0db4a766ab2b9a31d23fc68f230de9354471fb8cbd925c37562`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_massive_continuum_limit_v2.pdf.ots` certifies `3d_ising_massive_continuum_limit_v2.pdf` (SHA-256 `6929c43f8492997dbec714565bf249e753898b4bf2af4f54346ae4c56410d1fd`) — **Pending Bitcoin confirmation — submitted 2026-12-24 05:06 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **Zenodo:** https://zenodo.org/records/25582076
- **GitHub:** https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/tree/v2
- **Wayback Machine** (`https://zenodo.org/records/25582076`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/tree/v2`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-massive-continuum-limit`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_massive_continuum_limit_v2.pdf` and `3d_ising_massive_continuum_limit_v2.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
