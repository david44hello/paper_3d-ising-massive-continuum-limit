# Cryptographic Timestamp Proof — paper_3d-ising-massive-continuum-limit (v1)

This document certifies the exact cryptographic SHA-256 fingerprint(s) of the artifact(s) listed below
at the stated UTC time(s), using zero-trust, independently verifiable third-party timestamping protocols.
Only 32-byte SHA-256 hashes left the author's workstation to obtain these proofs.

## Timestamp Status at a Glance
- **Certified Artifact / Version:** `paper_3d-ising-massive-continuum-limit (v1)`
- **Proof Package Generated:** `2026-12-20 04:10:53 UTC`
- **Manifest (`SHA256SUMS.txt`) SHA-256:** `3a0c2293cf257d965e095ca4f94c216f7072e8123756fa495f70747c0ebf0d5c`
- **RFC 3161 Trusted Timestamp (Instant UTC):** **VERIFIED — 2026-12-20 04:10:47 UTC** (signed by DigiCert, serial `0xCC4FF78ABB1C3D021294C5D91407BEFE`; verified locally with OpenSSL against system CA root bundle)
- **OpenTimestamps (Bitcoin Blockchain):** **Pending Bitcoin confirmation — submitted 2026-12-20 04:10 UTC** (4 public Bitcoin calendar(s) committed; Bitcoin block inclusion typically completes in 1–2 hours; not yet Bitcoin-confirmed)

## Certified Files & Exact SHA-256 Fingerprints
| File | Size (bytes) | SHA-256 |
|---|---:|---|
| `SHA256SUMS` | 379 | `6759ab9fa5b3c30f03a9bb4de170a8f4a5fb1f87e31be6c2b100cbbc9a4d99a7` |
| `3d_ising_massive_continuum_limit_v1.pdf` | 890,679 | `aaba955fc4ee96953efdcfb60e4873fcb8bbc1a423efc88c7ddcb8f28459fbf8` |

## Cryptographic Proof Files in This Folder
- **RFC 3161 (`.tsr`):** `SHA256SUMS.txt.tsr` certifies `SHA256SUMS.txt` (SHA-256 `3a0c2293cf257d965e095ca4f94c216f7072e8123756fa495f70747c0ebf0d5c`) at **`2026-12-20 04:10:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **RFC 3161 (`.tsr`):** `3d_ising_massive_continuum_limit_v1.pdf.tsr` certifies `3d_ising_massive_continuum_limit_v1.pdf` (SHA-256 `aaba955fc4ee96953efdcfb60e4873fcb8bbc1a423efc88c7ddcb8f28459fbf8`) at **`2026-12-20 04:10:47 UTC`** via DigiCert (`http://timestamp.digicert.com`), status: **VERIFIED**.
- **OpenTimestamps (`.ots`):** `SHA256SUMS.txt.ots` certifies `SHA256SUMS.txt` (SHA-256 `3a0c2293cf257d965e095ca4f94c216f7072e8123756fa495f70747c0ebf0d5c`) — **Pending Bitcoin confirmation — submitted 2026-12-20 04:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).
- **OpenTimestamps (`.ots`):** `3d_ising_massive_continuum_limit_v1.pdf.ots` certifies `3d_ising_massive_continuum_limit_v1.pdf` (SHA-256 `aaba955fc4ee96953efdcfb60e4873fcb8bbc1a423efc88c7ddcb8f28459fbf8`) — **Pending Bitcoin confirmation — submitted 2026-12-20 04:10 UTC** (calendars: `https://alice.btc.calendar.opentimestamps.org`, `https://bob.btc.calendar.opentimestamps.org`, `https://btc.calendar.catallaxy.com`, `https://finney.calendar.eternitywall.com`).

## Public Links & Third-Party Web Archives
- **GitHub:** https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/tree/v1
- **Wayback Machine** (`https://github.com/david44hello/paper_3d-ising-massive-continuum-limit/tree/v1`): `unavailable` (Best-effort ping did not complete within 6s (TimeoutError: The read operation timed out))
- **Software Heritage** (`https://github.com/david44hello/paper_3d-ising-massive-continuum-limit`): `rate_limited` (Best-effort ping returned HTTP 429 (non-fatal))

## How Anyone Can Independently Verify This Proof

1. **Check that the artifact files match the signed manifest:**
   ```bash
   sha256sum -c SHA256SUMS.txt
   ```
2. **Verify the OpenTimestamps Bitcoin proof (no installation required):**
   - Drag and drop `SHA256SUMS.txt` and `SHA256SUMS.txt.ots` onto **https://opentimestamps.org**
   - Or drag and drop `3d_ising_massive_continuum_limit_v1.pdf` and `3d_ising_massive_continuum_limit_v1.pdf.ots` directly onto **https://opentimestamps.org**
   - Or from the command line (`opentimestamps-client`):
     ```bash
     ots verify SHA256SUMS.txt.ots
     ```
3. **Verify the instant RFC 3161 UTC timestamp with standard OpenSSL:**
   ```bash
   openssl ts -verify -in SHA256SUMS.txt.tsr -data SHA256SUMS.txt -CAfile /etc/ssl/certs/ca-certificates.crt
   openssl ts -reply -in SHA256SUMS.txt.tsr -text
   ```
